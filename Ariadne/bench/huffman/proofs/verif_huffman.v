Require Import VST.floyd.proofauto. Require Import
   VST.floyd.library. Require Import Huffman.huffman_full
   Huffman.spec_huffman. #[export] Existing Instance
   NullExtension.Espec.
Require Import Huffman.huff_defs Huffman.huff_lemmas Huffman.huff_libc
   Huffman.huff_small Huffman.huff_files Huffman.huff_dfe Huffman.huff_gsfm Huffman.huff_rest
   Huffman.huff_codes Huffman.huff_mem_encode Huffman.huff_decode
   Huffman.huff_top Huffman.huff_main.

(* VST's semax_func_cons, without its (here very slow) attempts to close
   the body goal by unification; the tycontext_subVG fact is proved once
   and reused (as in picol's verif_picol.v). *)
Ltac my_sfc L :=
  repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
  try_prove_tycontext_subVG L;
  eapply semax_func_cons;
    [ reflexivity
    | repeat apply Forall_cons; try apply Forall_nil; try computable; reflexivity
    | unfold var_sizes_ok; repeat constructor; try (simpl; rep_lia)
    | reflexivity | LookupID | LookupB
    | eapply (@semax_body_subsumption' _ _ _ _ _ _ _ _ L);
        [ first [ apply cspecs_sub_refl
                | split3; red; apply @sub_option_get;
                  repeat (apply Forall_cons; [reflexivity | ]); apply Forall_nil ]
        | repeat (apply Forall_cons; [ reflexivity | ]); apply Forall_nil
        | apply tycontext_sub_i99; assumption ]
    | ];
  repeat (eapply semax_func_cons_ext_vacuous; [reflexivity | reflexivity | LookupID | LookupB |]);
  try apply semax_func_nil.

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
  my_sfc body_xrealloc.
  my_sfc body_xmalloc.
  my_sfc body_put_u32.
  my_sfc body_get_u32.
  my_sfc body_numbytes_from_numbits.
  my_sfc body_get_bit.
  my_sfc body_reverse_bits.
  my_sfc body_new_code.
  my_sfc body_new_leaf_node.
  my_sfc body_new_nonleaf_node.
  my_sfc body_free_huffman_tree.
  my_sfc body_free_code.
  my_sfc body_free_encoder.
  my_sfc body_init_frequencies.
  my_sfc body_init_cache.
  my_sfc body_free_cache.
  my_sfc body_flush_cache.
  my_sfc body_write_cache.
  my_sfc body_get_symbol_frequencies.
  my_sfc body_get_symbol_frequencies_from_memory.
  my_sfc body_SFComp.
  my_sfc body_build_symbol_encoder.
  my_sfc body_calculate_huffman_codes.
  my_sfc body_write_code_table.
  my_sfc body_write_code_table_to_memory.
  my_sfc body_read_code_table.
  my_sfc body_memread.
  my_sfc body_read_code_table_from_memory.
  my_sfc body_do_file_encode.
  my_sfc body_do_memory_encode.
  my_sfc body_huffman_encode_file.
  my_sfc body_huffman_decode_file.
  my_sfc body_huffman_encode_memory.
  my_sfc body_huffman_decode_memory.
  semax_func_cons body_errno_value.
  Transparent peq. all: try ext_side. Opaque peq.
  semax_func_cons body_fputs_strerror.
  Transparent peq. all: try ext_side. Opaque peq.
  my_sfc body_open_error.
  my_sfc body_option_error.
  my_sfc body_usage.
  my_sfc body_huffcode_main.
  my_sfc body_memory_encode_file.
  my_sfc body_memory_decode_file.
  my_sfc body_memcpy.
  my_sfc body_memset.
  my_sfc body_qsort_insertion.
  my_sfc body_qsort_merge.
  my_sfc body_qsort_merge_sort.
  my_sfc body_qsort_bytes.
  my_sfc body_qsort.
  my_sfc body_main.
Qed.
