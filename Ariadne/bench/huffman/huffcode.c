#include "huffman.h"

#include <limits.h> /* fix 6 */
#include <stdio.h>
#include <stdlib.h>

/* fixes 8, 10: <errno.h>, <string.h> (strerror) and <unistd.h> (getopt)
   are no longer needed. */
#ifdef WIN32
#include <malloc.h>
#endif

static int memory_encode_file(FILE* in, FILE* out);
static int memory_decode_file(FILE* in, FILE* out);

/* fix 8: errno and fputs(strerror(e), f), in trusted.c */
int errno_value(void);
void fputs_strerror(int e, FILE* f);

/* fix 8: fprintf(stderr, "Can't open %s file '%s': %s\n", what, file,
   strerror(errno)) without a variadic call. */
static void open_error(const char* what, const char* file)
{
	int e = errno_value(); /* before fputs can change errno */
	fputs("Can't open ", stderr);
	fputs(what, stderr);
	fputs(" file '", stderr);
	fputs(file, stderr);
	fputs("': ", stderr);
	fputs_strerror(e, stderr);
	fputs("\n", stderr);
}

/* fix 10: glibc getopt's message "%s: %s -- '%c'\n". */
static void option_error(const char* prog, const char* message, int opt)
{
	fputs(prog, stderr);
	fputs(": ", stderr);
	fputs(message, stderr);
	fputs(" -- '", stderr);
	fputc(opt, stderr);
	fputs("'\n", stderr);
}

static void usage(FILE* out)
{
	fputs("Usage: huffcode [-i<input file>] [-o<output file>] [-d|-c]\n"
	      "-i - input file (default is standard input)\n"
	      "-o - output file (default is standard output)\n"
	      "-d - decompress\n"
	      "-c - compress (default)\n"
	      "-m - read file into memory, compress, then write to file (not default)\n",
	      out);
}

int main(int argc, char** argv)
{
	char memory = 0;
	char compress = 1;
	int opt;
	const char *file_in = NULL, *file_out = NULL;
	FILE* in = stdin;
	FILE* out = stdout;
	int close_in = 0;
	int close_out = 0;
	int rc = 0;
	int k;                      /* fix 10 */
	const char *p, *arg = NULL; /* fix 10 */

	/* Get the command line arguments.  fix 10: in place of
	   getopt(argc, argv, "i:o:cdhvm"), POSIX getopt's rules: options
	   end at "--", "-" or the first word not starting with '-';
	   "-dm" is "-d -m"; -i and -o take the rest of the word or the
	   next word. */
	for (k = 1; k < argc && argv[k][0] == '-' && argv[k][1] != '\0'; ++k)
	{
		p = argv[k] + 1;
		if (p[0] == '-' && p[1] == '\0')
			break;
		while (*p != '\0')
		{
			opt = *p++;
			if (opt == 'i' || opt == 'o')
			{
				if (*p != '\0')
					arg = p;
				else if (k + 1 < argc)
					arg = argv[++k];
				else
				{
					option_error(argv[0], "option requires an argument", opt);
					opt = 0; /* getopt's '?' */
				}
				p = "";
			}
			switch (opt)
			{
			case 'i':
				file_in = arg;
				break;
			case 'o':
				file_out = arg;
				break;
			case 'c':
				compress = 1;
				break;
			case 'd':
				compress = 0;
				break;
			case 'h':
				usage(stdout);
				return 0;
			case 'm':
				memory = 1;
				break;
			default:
				/* fix 10: getopt's message, except for 'v' (in its option
				   string, no case here) and 0 (reported above) */
				if (opt != 'v' && opt != 0)
					option_error(argv[0], "invalid option", opt);
				usage(stderr);
				return 1;
			}
		}
	}

	/* If an input file is given then open it. */
	if (file_in)
	{
		in = fopen(file_in, "rb");
		if (!in)
		{
			open_error("input", file_in); /* fix 8 */
			return 1;
		}
		close_in = 1;
	}

	/* If an output file is given then create it. */
	if (file_out)
	{
		out = fopen(file_out, "wb");
		if (!out)
		{
			open_error("output", file_out); /* fix 8 */
			if (close_in) /* fix 7 */
				fclose(in);
			return 1;
		}
		close_out = 1;
	}

	if (memory)
	{
		/* fix 7: fall through to the fclose calls */
		rc = compress ? memory_encode_file(in, out) : memory_decode_file(in, out);
	}
	else if (compress)
	{
		rc = huffman_encode_file(in, out);
	}
	else
	{
		rc = huffman_decode_file(in, out);
	}

	/* Since exit is about to happen, the fclose calls aren't necessary, but they make valgrind
	 * happy. */
	if (close_in)
	{
		fclose(in);
	}

	if (close_out)
	{
		fclose(out);
	}

	return rc;
}

static int memory_encode_file(FILE* in, FILE* out)
{
	unsigned char *buf = NULL, *bufout = NULL;
	unsigned int len = 0, cur = 0, inc = 1024, bufoutlen = 0;
	size_t n; /* fix 6 */

	/* fix 16: no assert(in && out); every caller passes open streams. */

	/* Read the file into memory.  fix 6: stop on a short read (end of
	   file or an error), and fail if len would wrap. */
	do
	{
		unsigned char* tmp;
		len += inc;
		tmp = (unsigned char*)realloc(buf, len);
		if (!tmp)
		{
			if (buf)
				free(buf);
			return 1;
		}

		buf = tmp;
		n = fread(buf + cur, 1, inc, in);
		cur += n;
	} while (n == inc && len <= UINT_MAX - inc);

	if (n == inc) /* fix 6 */
	{
		free(buf);
		return 1;
	}

	if (!buf)
		return 1;

	/* fix 17: the proof bounds the output by 32 bytes per input byte
	   plus the code table (8712 bytes), so it must fit in an unsigned. */
	if (cur > (UINT_MAX - 8713) / 32)
	{
		free(buf);
		return 1;
	}

	/* Encode the memory. */
	if (huffman_encode_memory(buf, cur, &bufout, &bufoutlen))
	{
		free(buf);
		return 1;
	}

	free(buf);

	/* Write the memory to the file. */
	if (fwrite(bufout, 1, bufoutlen, out) != bufoutlen)
	{
		free(bufout);
		return 1;
	}

	free(bufout);

	return 0;
}

static int memory_decode_file(FILE* in, FILE* out)
{
	unsigned char *buf = NULL, *bufout = NULL;
	unsigned int len = 0, cur = 0, inc = 1024, bufoutlen = 0;
	size_t n; /* fix 6 */
	/* fix 16: no assert(in && out); every caller passes open streams. */

	/* Read the file into memory.  fix 6: stop on a short read (end of
	   file or an error), and fail if len would wrap. */
	do
	{
		unsigned char* tmp;
		len += inc;
		tmp = (unsigned char*)realloc(buf, len);
		if (!tmp)
		{
			if (buf)
				free(buf);
			return 1;
		}

		buf = tmp;
		n = fread(buf + cur, 1, inc, in);
		cur += n;
	} while (n == inc && len <= UINT_MAX - inc);

	if (n == inc) /* fix 6 */
	{
		free(buf);
		return 1;
	}

	if (!buf)
		return 1;

	/* Decode the memory. */
	if (huffman_decode_memory(buf, cur, &bufout, &bufoutlen))
	{
		free(buf);
		return 1;
	}

	free(buf);

	/* Write the memory to the file. */
	if (fwrite(bufout, 1, bufoutlen, out) != bufoutlen)
	{
		free(bufout);
		return 1;
	}

	free(bufout);

	return 0;
}
