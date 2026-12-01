Require Import VST.floyd.proofauto.
Require Import VST.floyd.library.
Require Import Huffman.huffman_full Huffman.spec_huffman Huffman.huff_defs Huffman.huff_lemmas.
Require Import VST.msl.iter_sepcon.
#[export] Existing Instance NullExtension.Espec.
Local Open Scope logic.

Lemma body_reverse_bits : semax_body Vprog Gprog f_reverse_bits reverse_bits_spec. Admitted.
Lemma body_new_code : semax_body Vprog Gprog f_new_code new_code_spec. Admitted.
Lemma body_build_symbol_encoder : semax_body Vprog Gprog f_build_symbol_encoder build_symbol_encoder_spec. Admitted.
Lemma body_calculate_huffman_codes : semax_body Vprog Gprog f_calculate_huffman_codes calculate_huffman_codes_spec. Admitted.
Lemma body_flush_cache : semax_body Vprog Gprog f_flush_cache flush_cache_spec. Admitted.
Lemma body_write_cache : semax_body Vprog Gprog f_write_cache write_cache_spec. Admitted.
Lemma body_write_code_table_to_memory : semax_body Vprog Gprog f_write_code_table_to_memory write_code_table_to_memory_spec. Admitted.
Lemma body_do_memory_encode : semax_body Vprog Gprog f_do_memory_encode do_memory_encode_spec. Admitted.
Lemma body_write_code_table : semax_body Vprog Gprog f_write_code_table write_code_table_spec. Admitted.
Lemma body_read_code_table : semax_body Vprog Gprog f_read_code_table read_code_table_spec. Admitted.
Lemma body_huffman_decode_file : semax_body Vprog Gprog f_huffman_decode_file huffman_decode_file_spec. Admitted.
Lemma body_read_code_table_from_memory : semax_body Vprog Gprog f_read_code_table_from_memory read_code_table_from_memory_spec. Admitted.
Lemma body_huffman_decode_memory : semax_body Vprog Gprog f_huffman_decode_memory huffman_decode_memory_spec. Admitted.
Lemma body_huffman_encode_memory : semax_body Vprog Gprog f_huffman_encode_memory huffman_encode_memory_spec. Admitted.
Lemma body_huffcode_main : semax_body Vprog Gprog f_huffcode_main huffcode_main_spec. Admitted.
Lemma body_memory_encode_file : semax_body Vprog Gprog f_memory_encode_file memory_encode_file_spec. Admitted.
Lemma body_memory_decode_file : semax_body Vprog Gprog f_memory_decode_file memory_decode_file_spec. Admitted.
