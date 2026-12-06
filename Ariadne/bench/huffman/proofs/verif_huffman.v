Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Huffman.huffman_full
   Huffman.spec_huffman. #[export] Existing Instance
   NullExtension.Espec.
Require Import Huffman.huff_defs Huffman.huff_lemmas Huffman.huff_libc
   Huffman.huff_small Huffman.huff_files Huffman.huff_dfe Huffman.huff_gsfm Huffman.huff_rest
   Huffman.huff_codes Huffman.huff_mem_encode Huffman.huff_decode
   Huffman.huff_top Huffman.huff_main.
Require Import Huffman.ariadne_tactics.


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
  semax_func_cons body_assert_fail.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_malloc. apply semax_func_cons_malloc_aux.
  semax_func_cons body_realloc.
  { Transparent peq. ext_ret_tac. Opaque peq. simpl force_val. if_tac.
    { apply prop_right. subst. simpl. auto. }
    unfold PROPx, LOCALx, SEPx. simpl. normalize. entailer!. }
  semax_func_cons body_free.
  semax_func_cons body_exit.
  Transparent peq. all: try ext_side. Opaque peq.
  fast_sfc body_xrealloc.
  fast_sfc body_xmalloc.
  fast_sfc body_put_u32.
  fast_sfc body_get_u32.
  fast_sfc body_numbytes_from_numbits.
  fast_sfc body_get_bit.
  fast_sfc body_reverse_bits.
  fast_sfc body_new_code.
  fast_sfc body_new_leaf_node.
  fast_sfc body_new_nonleaf_node.
  fast_sfc body_free_huffman_tree.
  fast_sfc body_free_code.
  fast_sfc body_free_encoder.
  fast_sfc body_init_frequencies.
  fast_sfc body_init_cache.
  fast_sfc body_free_cache.
  fast_sfc body_flush_cache.
  fast_sfc body_write_cache.
  fast_sfc body_get_symbol_frequencies.
  fast_sfc body_get_symbol_frequencies_from_memory.
  fast_sfc body_SFComp.
  fast_sfc body_build_symbol_encoder.
  fast_sfc body_calculate_huffman_codes.
  fast_sfc body_write_code_table.
  fast_sfc body_write_code_table_to_memory.
  fast_sfc body_read_code_table.
  fast_sfc body_memread.
  fast_sfc body_read_code_table_from_memory.
  fast_sfc body_do_file_encode.
  fast_sfc body_do_memory_encode.
  fast_sfc body_huffman_encode_file.
  fast_sfc body_huffman_decode_file.
  fast_sfc body_huffman_encode_memory.
  fast_sfc body_huffman_decode_memory.
  semax_func_cons body_errno_value.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fputs_strerror.
  Transparent peq. all: try ext_side. Opaque peq.
  fast_sfc body_open_error.
  fast_sfc body_option_error.
  fast_sfc body_usage.
  fast_sfc body_huffcode_main.
  fast_sfc body_memory_encode_file.
  fast_sfc body_memory_decode_file.
  fast_sfc body_memcpy.
  fast_sfc body_memset.
  fast_sfc body_qsort_insertion.
  fast_sfc body_qsort_merge.
  fast_sfc body_qsort_merge_sort.
  fast_sfc body_qsort_bytes.
  fast_sfc body_qsort.
  fast_sfc body_main.
Qed.
