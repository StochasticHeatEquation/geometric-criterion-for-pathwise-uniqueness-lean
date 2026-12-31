"""Run stock Lean with an extra child-only no-fixed-map policy for small mappings.
The Lean 4.37 loader falls back to normal read(2) of the exact same artifacts.
No changed vm setting, environment privilege, library injection or patched Lean.
On hosts with generous limits run Lean directly. libseccomp API on Linux x86_64.
"""
import os,sys,ctypes as c,errno,platform
def narrow(cap):
 assert platform.machine()=='x86_64' and 0<cap<=65536
 lib=c.CDLL('libseccomp.so.2')
 class Match(c.Structure):_fields_=[('arg',c.c_uint),('op',c.c_int),('a',c.c_uint64),('b',c.c_uint64)]
 lib.seccomp_init.argtypes=[c.c_uint32];lib.seccomp_init.restype=c.c_void_p
 lib.seccomp_syscall_resolve_name.argtypes=[c.c_char_p];lib.seccomp_syscall_resolve_name.restype=c.c_int
 lib.seccomp_rule_add_array.argtypes=[c.c_void_p,c.c_uint32,c.c_int,c.c_uint,c.POINTER(Match)]
 lib.seccomp_load.argtypes=[c.c_void_p]
 lib.seccomp_release.argtypes=[c.c_void_p]
 ctx=lib.seccomp_init(0x7fff0000)
 assert ctx
 no=lib.seccomp_syscall_resolve_name(b'mmap')
 assert no>=0
 # Only small requests for fixed non-replacing addresses. All other calls retain the inherited policy.
 rule=(Match*2)(Match(1,3,cap,0),Match(3,7,0x100000,0x100000))
 assert lib.seccomp_rule_add_array(ctx,0x50000|errno.EEXIST,no,2,rule)==0
 assert lib.seccomp_load(ctx)==0
 lib.seccomp_release(ctx)
if __name__=='__main__':
 assert __debug__ and os.path.basename(sys.argv[2])=='lean'
 narrow(int(sys.argv[1]))
 os.execv(sys.argv[2],sys.argv[2:])

