/* Static branch probe for the C main emitted for RV64Evaluation.lean.
   Only the generated control flow is under test. No runtime is linked. */
typedef struct { int ok; } lean_object;
static lean_object result = { INIT_OK };

extern void observe_init(void);
extern void observe_end(void);
extern void observe_test(void);
extern void observe_run(void);
extern void observe_error(void);

static lean_object *initialize_marketing_RV64Evaluation(int builtin) {
    observe_init();
    return &result;
}

#define lean_setup_args(argc, argv) (argv)
#define lean_io_mark_end_initialization() observe_end()
#define lean_io_result_is_ok(res) (observe_test(), (res)->ok)
#define lean_dec_ref(res) ((void)0)
#define lean_init_task_manager() ((void)0)
#define lean_run_main(fn, argc, argv) (observe_run(), &result)
#define lean_finalize_task_manager() ((void)0)
#define lean_io_result_show_error(res) observe_error()
