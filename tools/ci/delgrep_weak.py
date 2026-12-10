#!/usr/bin/env python3
"""THE DELETION GREP of stage series U (notes/progress/U-plan.md §4 "Final acceptance" item 6; U-final.md §10):
no CODE in Weak/ (nor in the CI scripts and the cone/audit tools) names a construct series U deleted.

Token-level, over code only: Lean comments, docstrings and string literals are blanked first (a comment may name a
deleted module as PROVENANCE), `#` comments of the shell scripts likewise, and .md files are not read.  A token
matches when no word character precedes or follows it, so a dotted occurrence (`def SailK.aluVal`,
`Prog.lit_mpFF`) is a hit too.  The tokens are the "What is deleted" column of plan §1, §4 item 6's list, every
deleted module name and the deleted verdict families.  Then item 1's 68 (its plan §4.2, from the deletion list of
its §3.2): the havoc half `NoErrF` before item 1, the seven program covers that proved it and what only they used
(in SailKCover, SailKCoverL, the deleted SailKCoverMp, SailKJal and the row files; the scope cover `covS` stays).
Then item 2's lane SPEC (notes/progress/I2.md): the fixed-hook spec twins and bridges (the spec of runs, the Sail
instance, the scope, the run builder and the non-vacuity witnesses exist once, at a reservation predicate), with the
special `abbrev xr` (the bare `xr` is too short to be a token).  Then item 2's lane K: the fixed-hook emission (the
three text macros, `bndStep`/`hnodeStep`/`pstepV2` and the special `def hstep`: the name `hstep` itself survives as
SailL's step relation), the Emit ties, the walker and inversion bridges, the fixed-hook kit (`KStepX`, `KStep`, the
fixed `K*` statements, `kfix%` and its 42 `<class>_class` copies, `sc_class`, `amo_class`) and the fixed cycle cut
(`cyHead`, `riscvStep_split`, `cyHeadP_opaque`): the emission and every class lemma exist once, at a reservation
predicate `P`.  The token `match_reservation` not followed by `._rp` is not a deleted construct but the model's
fixed-hook wrapper of the SC's check: no code here may name it except as its `subst_cone%` copy
`match_reservation._rp` (the bare hook `xv6_resv_matches` is named on purpose by Emit.Model's `subst_cone%` and its tie
`riscvStepP_opaque`; lint's hook guard checks that no other root reaches it).  Then item 3's lane D: the second
dispatcher `KStepI`/`kstepI_sound` and its side condition `KSide`, SailLLeaf's dispatchers `load_class`/`store_class`/
`br_class` and its value copies `itypeV`/`shiftV`/`rtypeV`/`btypeC`: the class lemmas are dispatched once
(`Cor.kstepU` over SailKStepI's per-form lemmas).  Then item 3's lane G: `ExOkL` and what only it used (`exOk`,
`exOk_mono`, CplExec's `exOkB`/`exOkLB`/`exOkL_of`): the walker tests Emit's own exclusive-access guards, so
`walk_run` takes nothing from the instance.  Then item 5: `splitTso`, the oracle's FENCE.TSO rewriting of the cycle
(the walker's barrier arm emits the parked half).  Then item 4's merges: the second adequacy file `SailLAdeqPi` (its
theorem is THE escape adequacy in SailLAdeq), the cover copy `cover_aux` and `obsL0_nsL`/`filterMap_nsL0`, the row
wrappers `adeqA`/`adeqW` with RowA's `lowW_of_lowSt` and RowD's `qLD_low`/`qWW_low`/`qRR_low` (one `Hart.adeq_row`
over `Hart.LowW`), RowH's `hartLCo` and Hart's `bneNextI` (one op-generic `Hart.hartLC`), and `loadRun_ifv` (the
`vi = 0` copy of `loadRunV_ifv`: Machine.lean has one run-level read).

Item 7 (I7.md): the old names of the rename and the dropped namespaces; `RvwmoExec`, `rvwmoExec_erase`,
`rvwmo_complete_sail`, `rvwmo_forbid_of_sail`, `inScope_of_scope`, `inScopeO_of_scope`, `exec_of`, `exec_ran`,
`mach_ran`, `ExecRan`, `MachRan`, `load_class`, `store_class`, `sc_class`, `amo_class` and `<class>_class` are
retired as tokens, because the parametrised forms now carry those names (I7.md "Reused names").

Usage: tools/ci/delgrep_weak.py [REPO]      (default: this checkout).  Run by tools/ci/lint.sh.
Exit status 1 iff a code hit is found.
"""
import re, sys, os, glob
root = sys.argv[1] if len(sys.argv) > 1 else os.path.dirname(os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# the plan's list (§4 item 6) + the rest of §1's "What is deleted" column; then item 1's (its plan §4.2); then item 2's
# (SPEC's 16, K's 35: its DESIGN rev 2 §4.4); then item 3's (lane D's 10, lane G's 6: its DESIGN rev 2 §4.4); then
# item 5's 1 (`splitTso`); then item 4's 13 (M-ADEQ's 1, M-COVER's 3, M-ROW's 8, FZ's 1: its DESIGN rev 2 §4.4)
TOK = r'''litStep litStepF Weak\.Mini Ref\.Instr RefProg asmInstr asmProg encF MProg wpPF PF\.adequacy OwnA\w* HartLift
wpHP aluVal brCond memEv_of_memEvS memEv keepE quietL quietLab qPost qPosts instrR ctrlP regWP ldF3 stF3
lEnc sEnc aEnc rEnc bEnc jEnc uEnc wEnc fenceEnc lwEnc wk_eq_wkX wk_bridge bridge_cont bridge_sil sNext
validRun_solo reachH translationOff refFinalMem refRow refObsLoad machRow streamStep validRun_lift LRmw
finalMemOf Mach\.finalMem toBytes bytesVal byteList bv8 drefM stepI symRun XI fence_ww fence_r_rw fence_rw_rw
fence_r_r atEnd wp_spinE PFRun\.done litDone MachExplore MachSound MachComplete MachSail MachCerts MachCert
MachNota MachTornWit LitProg SailLProg LitmusOracle LitmusParse RefCheck RefTests RefLitmus RefLitmus2 RefX
RefOps CoreKit\w* CoreLit\w* CoreDefs CoreRun CoreAdeq kitAdeq sim_[a-z]\w* lit_\w+ refFromLit\w* refLit_\w+
refChk\w* memStep\.rmw SailS0Fetch SailS0Mp SailS0Run SailS0Emit SailKMp sail_mpFF_K wk_frame imgF psF txF
exists_sound forbid_sound probe_sound certOk_sound explorerStep_sound promisesFirst
SailLAdeqPi
NoErrF NoErrFP noErrF_of_P noErrFP_of_cover noErrF_of_cover cover_runs noHavoc noHavoc_of progRun_of_solo
noErrF_lines noErrFP_lines progCover_line covL lineOk linesOk linesOk_get addrB pinV_none pins_end pins_wrX
SailKCoverMp covMp0 covMp1 cover_mp0 cover_mp1 covLine cover_line LineStep cover_lbDatas lineOkA linesOkA
linesOkA_get progCover_lineA noErrF_linesA walkC_ofA walkC_of_KA walk_line amoOk notCas covX covX_next covX_cover
walkC_of_KX lrScSc_cover lbLrsc_cover0 lbLrsc_cover1 pinsW covCo cover_co noErrFP_co CoI walkC_of_K
walkC_of_KStepP jSelf_classP jSelf_class jTgt_zero invLbD invMpA0 invMpA1 invDR0 invDR1 invSca coI1 coI2 amoB
amoAddr_of notCas_ne \w+_noErrFP?
cover_aux obsL0_nsL filterMap_nsL0
rvwmoExecP_opaque pstepV2_shape anyFab_pstepV2P_opaque pstepV2_tsBlind pstepV2_fab
KStepI kstepI_sound KSide br_class itypeV shiftV rtypeV btypeC
adeqA adeqW lowW_of_lowSt qLD_low qWW_low qRR_low hartLCo bneNextI
bndStep hnodeStep bnd_text% hnode_text% hstep_text% bndStepP_opaque hnodeStepP_opaque hstepP_opaque
pstepV2P_opaque pstepV2 pstepV2_bnd pstepV2_park pstepV2_of_P pstepV2P_of pstepV2_scBnd KStepX KStep
KStepXP_opaque KStepP_opaque KStepP\.fix kfix% KLoad KStore KAluI KAluR KBr KAmo KAmoP\.fix
cyHead riscvStep_split cyHeadP_opaque match_reservation(?!\._rp)
ExOkL exOk exOk_mono exOkB exOkLB exOkL_of
splitTso
loadRun_ifv'''.split()
# item 7: the old names (notes/progress/I7-names.tsv)
TOK += r'''ExecRanP KAmoP KBrP KLoadP KLrP KScMatchP KScNoMatchP KScP KStepP KStepXP KStoreP MachRanP RvwmoExecP SProg
add_classP addi_classP addiw_classP amo_classP amo_d00P amo_d01P amo_d10P amo_d11P amo_w00P amo_w01P amo_w10P
amo_w11P and_classP andi_classP beq_classP bge_classP bgeu_classP blt_classP bltu_classP bndStepP bndStepP_nonRd
bne_classP btype_classP exec_ofP exec_ranP fence_classP fence_tso_classP hnodeStepP hnodeStepP_fab hnodeStepP_foot
hnodeStepP_rd hstepP inScopeOP_of_scope inScopeP_of_scope itype_classP jal_classP lb_classP lbu_classP ld_classP
lh_classP lhu_classP load_classP lr_classP lui_classP lw_classP lwu_classP mach_ranP or_classP ori_classP pstepV2P
pstepV2P_amoPend_none pstepV2P_amoPend_some pstepV2P_bndClean pstepV2P_bndSC pstepV2P_exSeen pstepV2P_fab
pstepV2P_foot pstepV2P_labOk pstepV2P_lrFresh pstepV2P_park pstepV2P_scBnd pstepV2P_shape pstepV2P_tsBlind
pstepV2_barrier pstepV2_branchAnnounce pstepV2_choose pstepV2_cycleCount pstepV2_getCycleCount pstepV2_instrAnnounce
pstepV2_message pstepV2_node pstepV2_regRead pstepV2_regWrite ref_addrpo_valid ref_amoStorePart ref_armWeak ref_coRR
ref_coRR2 ref_coRW1 ref_coRW2 ref_coWR ref_coWR0 ref_coWW ref_coh ref_datarfi ref_iriwF ref_isa2F ref_lbAcq
ref_lbCtrls ref_lbCtrlsBeq ref_lbDatas ref_lbLrsc ref_lbRel ref_lb_allowed ref_lbdd ref_lbfd59 ref_lrScSc
ref_mpAmoCtrl ref_mpAmoData ref_mpAmoRlAq ref_mpFAddr ref_mpFAmo ref_mpFF ref_mpFFrr ref_mpLoop ref_mp_allowed
ref_oota42 ref_parInc ref_ramAq ref_rng ref_sbFF ref_sb_allowed ref_seqT ref_trapLb_allowed ref_trapOota_allowed
ref_w22F ref_wrcF ref_wsub rtype_classP rvwmoExecP_erase rvwmoExecP_erase_mp rvwmo_completeP rvwmo_forbid_of_sailP
sail_addrpo_valid sail_amoStorePart sail_armWeak sail_coRR sail_coRR2 sail_coRW1 sail_coRW2 sail_coWR sail_coWR0
sail_coWW sail_coh sail_datarfi sail_iriwF sail_isa2F sail_lbAcq sail_lbCtrls sail_lbCtrlsBeq sail_lbDatas
sail_lbLrsc sail_lbRel sail_lbdd sail_lbfd59 sail_lrScSc sail_mixSca sail_mpAmoCtrl sail_mpAmoData sail_mpAmoRlAq
sail_mpFAddr sail_mpFAmo sail_mpFF sail_mpFFrr sail_mpLoop sail_oota42 sail_parInc sail_ramAq sail_rng sail_sbFF
sail_seqT sail_w22F sail_wrcF sail_wsub sb_classP sc_classP sd_classP shStep_pstepV2P sh_classP shift_classP
sll_classP slli_classP slt_classP slti_classP sltiu_classP sltu_classP sra_classP srai_classP srl_classP srli_classP
store_classP sub_classP sw_classP v2Rd2 v2Roles wkX wkX_bind wkX_frame wkX_sc_irrel wkX_transfer xor_classP
xori_classP'''.split()
pats = [(t, re.compile(r'(?<![\w])' + t + r'(?![\w])')) for t in TOK]
SPECIAL = [('def wk ', re.compile(r'\bdef\s+wk\s')), ('theorem sep', re.compile(r'\btheorem\s+sep\b')),
           ('abbrev xr', re.compile(r'\babbrev\s+xr\b')), ('def hstep', re.compile(r'\bdef\s+hstep\s'))]
# item 7: the dropped namespaces and provenance names (I7.md)
SPECIAL += [(t, re.compile(t)) for t in (
    r'Weak\.Prom\b',
    r'(?<![\w.])(?:Cmp|Cor|Cpl|EmitP|HL|Mach|PF|Prog|Ref|SailK|SailL|SailS0b?)\.',
    r'\bSailS0b?\b',
    r'\bRow(?:A|Co|D|F|H|X)\b',
    r'\bXWalk\b',
    r'\bWeakInterpProj\b',
    )]
def strip(s):
    out = []; i = 0; d = 0; n = len(s)
    while i < n:
        if s.startswith('/-', i): d += 1; i += 2; out.append('  '); continue
        if d > 0:
            if s.startswith('-/', i): d -= 1; i += 2; out.append('  '); continue
            out.append('\n' if s[i] == '\n' else ' '); i += 1; continue
        if s.startswith('--', i):
            j = s.find('\n', i); j = n if j < 0 else j; out.append(' ' * (j - i)); i = j; continue
        if s[i] == '"':
            j = i + 1
            while j < n and s[j] != '"':
                j += 2 if s[j] == '\\' else 1
            out.append('"' + ' ' * (j - i - 1) + '"'); i = j + 1; continue
        out.append(s[i]); i += 1
    return ''.join(out)
files = sorted(glob.glob(os.path.join(root, 'Weak/**/*.lean'), recursive=True)) + [os.path.join(root, 'Weak.lean')]
files += sorted(glob.glob(os.path.join(root, 'tools/ci/*.sh'))) + [os.path.join(root, 'tools/cone/Cone.lean'), os.path.join(root, 'tools/audit/Audit.lean')]
hits = 0
for f in files:
    raw = open(f).read()
    code = strip(raw) if f.endswith('.lean') else '\n'.join(l.split('#')[0] for l in raw.split('\n'))
    for ln, (cl, rl) in enumerate(zip(code.split('\n'), raw.split('\n')), 1):
        for name, p in pats + SPECIAL:
            if p.search(cl):
                print(f'{os.path.relpath(f, root)}:{ln}: [{name}] {rl.strip()[:140]}'); hits += 1
print(f'delgrep: {len(files)} files, {len(TOK) + len(SPECIAL)} tokens, {hits} code hit(s)')
sys.exit(1 if hits else 0)
