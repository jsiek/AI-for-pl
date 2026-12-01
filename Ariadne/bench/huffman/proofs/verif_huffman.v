Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Huffman.huffman_full
   Huffman.spec_huffman. #[export] Existing Instance
   NullExtension.Espec.
Require Import Huffman.huff_defs Huffman.huff_lemmas Huffman.huff_libc
   Huffman.huff_small Huffman.huff_files Huffman.huff_dfe Huffman.huff_gsfm Huffman.huff_rest
   Huffman.huff_main.

(* OPEN.  The script below goes through prove_semax_prog and the external
   functions; the first internal function (xrealloc) makes VST's
   semax_func_cons prove tycontext_subVG by [compute] on the whole Gprog,
   which normalizes the preconditions mentioning [prog] (main_spec,
   huffcode_main_spec) and runs out of memory in this environment
   (exit 137 after ~45 minutes).  The remaining steps would be
   [semax_func_cons body_X] for each function, in the order of prog:
     xrealloc xmalloc put_u32 get_u32 numbytes_from_numbits get_bit
     reverse_bits new_code new_leaf_node new_nonleaf_node free_huffman_tree
     free_code free_encoder init_frequencies init_cache free_cache
     flush_cache write_cache get_symbol_frequencies
     get_symbol_frequencies_from_memory SFComp build_symbol_encoder
     calculate_huffman_codes write_code_table write_code_table_to_memory
     read_code_table memread read_code_table_from_memory do_file_encode
     do_memory_encode huffman_encode_file huffman_decode_file
     huffman_encode_memory huffman_decode_memory assert_fail(ext)
     errno_value(ext) fputs_strerror(ext) open_error option_error usage
     huffcode_main memory_encode_file memory_decode_file memcpy memset
     qsort_insertion qsort_merge qsort_merge_sort qsort_bytes qsort main. *)
Lemma prog_correct : semax_prog prog tt Vprog Gprog.
Proof.
  prove_semax_prog.
  semax_func_cons body_fopen.
  { Transparent peq. ext_ret_tac. Opaque peq. simpl force_val. if_tac.
    { apply prop_right. subst. simpl. auto. }
    unfold PROPx, LOCALx, SEPx. simpl. normalize.
    sep_apply FILE_handle_ptr. Intros. apply prop_right. destruct v1; auto. }
  semax_func_cons body_fclose.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fseek.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fread.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fwrite.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fgetc.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fputc.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fputs.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_malloc. apply semax_func_cons_malloc_aux.
  semax_func_cons body_realloc.
  { Transparent peq. ext_ret_tac. Opaque peq. simpl force_val. if_tac.
    { apply prop_right. subst. simpl. auto. }
    unfold PROPx, LOCALx, SEPx. simpl. normalize. entailer!. }
  semax_func_cons body_free.
  semax_func_cons body_exit.
  Transparent peq. all: try ext_side. Opaque peq.
Admitted.
