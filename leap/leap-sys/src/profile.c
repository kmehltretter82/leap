// LLVM's profile runtime in a build instrumented for profile-guided optimisation (rustc's -Cprofile-generate),
// reached through weak references: in every other build the runtime is not linked and the hooks do nothing.
// A forked build worker starts its own counts (the parent's stay with the parent), and a process that ends at once
// (_exit, which runs no exit handlers) writes its counts first.

#ifdef __APPLE__
#include <dlfcn.h>
#include <pthread.h>
#include <stdint.h>

static uint32_t leap_main_thread;

__attribute__((constructor)) static void leap_record_main_thread(void) {
    leap_main_thread = (uint32_t)pthread_mach_thread_np(pthread_self());
}

uint32_t leap_main_thread_port(void) {
    return leap_main_thread;
}

void leap_profile_after_fork(void) {
    void (*reset)(void) = (void (*)(void))dlsym(RTLD_DEFAULT, "__llvm_profile_reset_counters");
    if (reset) reset();
}

void leap_profile_flush(void) {
    int (*write_file)(void) = (int (*)(void))dlsym(RTLD_DEFAULT, "__llvm_profile_write_file");
    if (write_file) write_file();
}
#else
extern int __llvm_profile_write_file(void) __attribute__((weak));
extern void __llvm_profile_reset_counters(void) __attribute__((weak));

void leap_profile_after_fork(void) {
    if (__llvm_profile_reset_counters) __llvm_profile_reset_counters();
}

void leap_profile_flush(void) {
    if (__llvm_profile_write_file) __llvm_profile_write_file();
}
#endif
