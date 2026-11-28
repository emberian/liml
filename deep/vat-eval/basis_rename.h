/* Force-included (cc -include) when compiling the unchanged upstream basis_ffi.c:
   its entry points get the names replay_ffi.c calls.  The empty-name FFI `ffi`,
   cml_exit, cml_err and cml_clear keep their names. */
#define main                 basis_main
#define ffiget_arg_count     basis_ffiget_arg_count
#define ffiget_arg_length    basis_ffiget_arg_length
#define ffiget_arg           basis_ffiget_arg
#define ffiread              basis_ffiread
#define ffiopen_in           basis_ffiopen_in
#define ffiopen_out          basis_ffiopen_out
#define fficlose             basis_fficlose
#define ffiwrite             basis_ffiwrite
#define ffikernel_ffi        basis_ffikernel_ffi
#define ffipoll_sigint       basis_ffipoll_sigint
#define fficustom            basis_fficustom
#define ffidouble_fromString basis_ffidouble_fromString
#define ffidouble_toString   basis_ffidouble_toString
#define ffidouble_fromInt    basis_ffidouble_fromInt
#define ffidouble_toInt      basis_ffidouble_toInt
#define ffidouble_pow        basis_ffidouble_pow
#define ffidouble_ln         basis_ffidouble_ln
#define ffidouble_exp        basis_ffidouble_exp
#define ffidouble_floor      basis_ffidouble_floor
#define ffiexit              basis_ffiexit
