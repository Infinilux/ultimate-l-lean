import UltimateL_WoodinGHNormKeyScan
import UltimateL_WoodinGHNormRawExists

/-! Compile the key-global quantifier without treating another chart's
real names as names in the current chart. Each competitor is first read
as its actual signed pullback, then tested with its own ten names. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
attribute [local irreducible] gh_real_edge_t ghTablePair ghNormRawAt ghNormSignedGood_t ghNormSignedAsk_t ghNormMainLaneAt ghNormExistsBlock ghNormBlockVals ghNormKeyScan
set_option maxHeartbeats 1000000

/-- Old k slots in the competitor environment; the new 0th inherited
slot immediately before them is the signed code. -/
def ghNormRivalLift {k} : Fin k → Fin ((k+1)+10) :=
  ghNormOldIx (k:=k+1) 10 ∘ Fin.succ

def ghNormRivalCode {k} : Fin ((k+1)+10) := ghNormOldIx (k:=k+1) 10 0

def ghNormRivalNames {k} : Fin 10 → Fin ((k+1)+10) := ghNormNameIx (k:=k+1) 10

private noncomputable def rivalRaw {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k)
    (p q : Fin k) (u : Fin 7 → Fin k) : Rt_form_m ((k+1)+10) :=
  let shift := ghNormRivalLift (k:=k)
  let p' := shift p
  let q' := shift q
  let ok := ghNormSignedGood_t p' q' (shift ∘ u)
  let ask := ghNormSignedAsk_t p' q' (shift ∘ u)
  let raw := ghNormRawAt eval (shift ∘ a) p' q' ghNormRivalNames ok ask
  ghNormMainLaneAt (gh_rt_decode_m ask raw id (Fin.cases ghNormRivalCode id)) id p' q'

/-- The key comparator on the original packet can use an independent
authenticated ordinal lane. The raw-candidate half is always the same. -/
noncomputable def ghNormBadRival {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k)
    (p q : Fin k) (u : Fin 7 → Fin k) (earlier : Rt_form_m ((k+1)+10)) :
    Rt_form_m ((k+1)+10) :=
  .conj (rivalRaw eval a p q u) earlier

theorem gh_norm_named_shape_reindex {m m'} {w R f g H T L G : M.Domain}
    {ns : Fin 10 → Fin m} {ns' : Fin 10 → Fin m'} {v : Fin m → M.Domain}
    {v' : Fin m' → M.Domain} {o : Fin 10 → M.Domain}
    (eq : ∀ i, v (ns i)=v' (ns' i))
    (h : GhNormNamedShape (M:=M) w R f g H T L G ns v o) :
    GhNormNamedShape (M:=M) w R f g H T L G ns' v' o :=
  ⟨h.lane,h.chart,fun i => (eq i) ▸ h.values i,h.full,h.core,
    by rw [← eq 6,← eq 5];exact h.tag⟩

private theorem rival_raw_exact {b : Basis M} {R f g H A Q C Tₐ Gₐ Y c : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hR : M.MemberSubset H R) (qR : M.MemberSubset Q R)
    (tag : GhNormTwoLanes b.w R f g (ghNormPackedLanes Z b.w R f g A H) Q C)
    (arith : GhNormArithmeticDiagram Z b b.w R f g Tₐ A Gₐ)
    (cell : GhNormSignedCodeCell (b:=b) R f g H c Y)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (p q : Fin k) (u : Fin 7 → Fin k)
    (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀ i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) Gₐ)
    (n : Fin 10 → M.Domain) (nr : ∀ i,M.mem (n i) R) :
    let s := ghNormBlockVals 10 n (Fin.cases c v)
    Rt_truth_d C R (rivalRaw eval a p q u) s ↔
      ∃ T L G o, GhNormNamedShape (M:=M) b.w R f g Y T L G ghNormRivalNames s o ∧
        GhNormSeedDownset Z R b.T (o 1) (o 2) ∧
        GhNormAdmittedPass Z eval b.w R b.T (v (a 0)) f g Y := by
  dsimp only
  let s := ghNormBlockVals 10 n (Fin.cases c v)
  let sh := ghNormRivalLift (k:=k)
  let p' := sh p
  let q' := sh q
  let c' := ghNormRivalCode (k:=k)
  let ok := ghNormSignedGood_t p' q' (sh ∘ u)
  let ask := ghNormSignedAsk_t p' q' (sh ∘ u)
  let raw := ghNormRawAt eval (sh ∘ a) p' q' ghNormRivalNames ok ask
  let pack := ghNormPackedLanes Z b.w R f g A
  have back (i : Fin k) : s (sh i)=v i := gh_norm_block_old n (Fin.cases c v) i.succ
  have sc : s c'=c := gh_norm_block_old n (Fin.cases c v) 0
  have sf : s p'=f := (back p).trans vf
  have sg : s q'=g := (back q).trans vg
  have sr : ∀ i,M.mem (s i) R := gh_norm_block_real n (Fin.cases c v) nr (Fin.cases cell.1 vr)
  have sn i : Rd_entry_d (s ((sh ∘ u) i)) (ghNormArithmeticValues b R i) Gₐ :=
    (back (u i)).symm ▸ names i
  have sx : s ((sh ∘ a) 0)=v (a 0) := back _
  have slots' : s ∘ (sh ∘ a) = fun i => [s ((sh ∘ a) 0),f,g].get i := by
    rw [show s ∘ (sh ∘ a) = v ∘ a from funext (fun i=>back (a i)),slots,sx]
  have parser := gh_norm_concrete_cone_template Z arith bs.reals idx p' q' (sh ∘ u) s sf sg sr sn
  have outer := gh_norm_tagged_main_at Z bs.reals idx (parser.packSubset H hR) qR tag
    (gh_rt_decode_m ask raw id (Fin.cases c' id)) id p' q' s sf sg sr
  have ap : s ∘ Fin.cases c' id = Fin.cases c s :=
    funext (Fin.cases sc (fun _ => rfl))
  have virt := gh_rt_decode_truth ask raw id (Fin.cases c' id) s
    (fun z zr => by rw [ap];exact parser.read H c Y hR cell z zr) sr
  have out := gh_norm_concrete_raw_at Z bs dc idx ad (gh_norm_signed_cell_subset cell) arith
    eval (sh ∘ a) p' q' ghNormRivalNames (sh ∘ u) s sf sg sr slots' sn
  rw [sx] at out
  exact outer.trans (virt.trans out)

/-- Soundness and completeness of the real key minimum test. The
remaining argument is the exact comparator signal, established from the
separate checked ordinal packet and the genuine signed generator tests. -/
theorem gh_norm_key_minimum_exact {b : Basis M} {R f g H A Q C Tₐ Gₐ B β t : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hR : M.MemberSubset H R) (qR : M.MemberSubset Q R)
    (tag : GhNormTwoLanes b.w R f g (ghNormPackedLanes Z b.w R f g A H) Q C)
    (arith : GhNormArithmeticDiagram Z b b.w R f g Tₐ A Gₐ)
    {k} (eval : Rt_form_m 4) (a : Fin 3 → Fin k) (p q : Fin k) (u : Fin 7 → Fin k)
    (v : Fin k → M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀ i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀ i,Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) Gₐ)
    (earlier : Rt_form_m ((k+1)+10))
    (earlier_exact : ∀ c Y, GhNormSignedCodeCell (b:=b) R f g H c Y →
      ∀ n : Fin 10 → M.Domain, (∀ i,M.mem (n i) R) → ∀ T L G o,
        let s := ghNormBlockVals 10 n (Fin.cases c v)
        GhNormNamedShape (M:=M) b.w R f g Y T L G ghNormRivalNames s o →
        (Rt_truth_d C R earlier s ↔ GhNormEarlierKey Z R b.T (o 1) (o 4) (o 6) B β t)) :
    Rt_truth_d C R (ghNormKeyScan p q (ghNormSignedGood_t p q u) (ghNormSignedAsk_t p q u)
      (ghNormBadRival eval a p q u earlier)) v ↔
      ∀ r H' B' β' t', GhNormConeReal Z (b:=b) R H r H' → GhSignedReducible Z R b.T H H' →
        GhNormEligible Z R b.T (GhNormActualRaw Z eval b.w R b.T (v (a 0)) f g) H' B' β' t' →
        ¬ GhNormEarlierKey Z R b.T B' β' t' B β t := by
  have parser := gh_norm_concrete_cone_template Z arith bs.reals idx p q u v vf vg vr names
  rw [gh_norm_key_scan_exact Z bs idx hR qR tag p q v vf vg vr parser]
  have aligned (c : M.Domain) (n : Fin 10 → M.Domain) (i : Fin 10) :
      ghNormBlockVals 10 n (Fin.cases c v) (ghNormRivalNames i) = n i :=
    gh_norm_block_name n (Fin.cases c v) i
  constructor
  · intro no r Y B' β' t' code rev elig earlier'
    obtain ⟨c,cell⟩ := gh_norm_signed_code_cell_complete Z bs idx (gh_norm_cone_real_sound Z code)
    obtain ⟨pass,n,T,L,G,o,nr,sh,hB,hβ,ht,down⟩ :=
      (gh_norm_raw_key_named_iff Z bs (gh_norm_signed_cell_subset cell) eval).mp elig.1
    have sh' : GhNormNamedShape (M:=M) b.w R f g Y T L G ghNormRivalNames
        (ghNormBlockVals 10 n (Fin.cases c v)) o :=
      gh_norm_named_shape_reindex (fun i => (aligned c n i).symm) sh
    have rr := rival_raw_exact Z bs dc idx ad hR qR tag arith cell eval a p q u v vf vg vr slots names n nr
    have comp := earlier_exact c Y cell n nr T L G o
    dsimp only at comp
    refine no c Y cell rev n nr ⟨rr.mpr ⟨T,L,G,o,sh',down,pass⟩,
      (comp sh').mpr ?_⟩
    simpa only [hB,hβ,ht] using earlier'
  · intro no c Y cell rev n nr hb
    have rr := rival_raw_exact Z bs dc idx ad hR qR tag arith cell eval a p q u v vf vg vr slots names n nr
    obtain ⟨T,L,G,o,s,cone,pass⟩ := rr.mp hb.1
    have sh : GhNormNamedShape (M:=M) b.w R f g Y T L G id n o :=
      gh_norm_named_shape_reindex (aligned c n) s
    have yr := gh_norm_signed_cell_subset cell
    have raw := gh_norm_shape_inhabits_raw Z bs.reals yr nr eval sh cone pass
    have gen := gh_norm_chart_core_frame Z bs.reals yr cone (sh.full ▸ sh.core)
    obtain ⟨r,rr,code⟩ := gh_read_cone Z bs (gh_norm_signed_code_cell_sound Z cell)
    have comp := earlier_exact c Y cell n nr T L G o
    dsimp only at comp
    exact no r Y (o 1) (o 4) (o 6) ⟨rr,code⟩ rev ⟨raw,o 2,o 3,o 5,gen⟩
      ((comp s).mp hb.2)

#print axioms gh_norm_key_minimum_exact
end UltimateL.Intro.RankMarker
