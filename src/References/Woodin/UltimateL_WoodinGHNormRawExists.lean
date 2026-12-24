import UltimateL_WoodinGHNormRawAt
import UltimateL_WoodinGHNormFiniteRealBlock
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse UltimateL.Intro.Remark44.Bounded
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


noncomputable def ghNormRawExists {k} (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k)
    (u : Fin 7→Fin k) : Rt_form_m k :=
  let old := ghNormOldIx (k:=k) 10
  let f := old p
  let g := old q
  ghNormExistsBlock 10 (ghNormRawAt eval (old ∘ a) f g (ghNormNameIx 10)
    (ghNormSignedGood_t f g (old ∘ u)) (ghNormSignedAsk_t f g (old ∘ u)))

private theorem same_names {m m'} {w R f g H T L G : M.Domain}
    {n : Fin 10→Fin m} {n' : Fin 10→Fin m'} {v : Fin m→M.Domain} {v' : Fin m'→M.Domain}
    {o : Fin 10→M.Domain} (eq : ∀i, v (n i)=v' (n' i))
    (s : GhNormNamedShape (M:=M) w R f g H T L G n v o) :
    GhNormNamedShape (M:=M) w R f g H T L G n' v' o :=
  ⟨s.lane,s.chart,fun i=>(eq i) ▸ s.values i,s.full,s.core,by rw [←eq 6,←eq 5];exact s.tag⟩

/-- All ten potentially noncanonical real names are existentially
hidden. Success of one concrete real-only test is equivalent to
membership in the identical intrinsic eligible family used in the
canonical H/B/stage/tag semantic minimization theorem. -/
theorem gh_norm_raw_exists_exact {k} {b : Basis M} {R f g H A C I : M.Domain}
    (bs : b.Valid Z R) (dc : Dc_d J b.w) (idx : Kc_index_d J b.w f g) (ad : AD_d J)
    (hr : M.MemberSubset H R) (arith : GhNormArithmeticDiagram Z b b.w R f g C A I)
    (eval : Rt_form_m 4) (a : Fin 3→Fin k) (p q : Fin k) (u : Fin 7→Fin k)
    (v : Fin k→M.Domain) (vf : v p=f) (vg : v q=g) (vr : ∀i,M.mem (v i) R)
    (slots : v ∘ a = fun i => [v (a 0),f,g].get i)
    (names : ∀i, Rd_entry_d (v (u i)) (ghNormArithmeticValues b R i) I) :
    Rt_truth_d (ghNormPackedLanes Z b.w R f g A H) R (ghNormRawExists eval a p q u) v ↔
      ∃B β t, GhNormActualRaw Z eval b.w R b.T (v (a 0)) f g H B β t := by
  let O := ghNormPackedLanes Z b.w R f g A H
  let old := ghNormOldIx (k:=k) 10
  let new := ghNormNameIx (k:=k) 10
  let ok := ghNormSignedGood_t (old p) (old q) (old ∘ u)
  let ask := ghNormSignedAsk_t (old p) (old q) (old ∘ u)
  let body := ghNormRawAt eval (old ∘ a) (old p) (old q) new ok ask
  change Rt_truth_d O R (ghNormExistsBlock 10 body) v ↔ _
  rw [gh_norm_exists_block_exact]
  have matrix (n : Fin 10→M.Domain) (nr : ∀i,M.mem (n i) R) :
      Rt_truth_d O R body (ghNormBlockVals 10 n v) ↔ ∃T L G o,
        GhNormNamedShape (M:=M) b.w R f g H T L G id n o ∧ GhNormSeedDownset Z R b.T (o 1) (o 2) ∧
          GhNormAdmittedPass Z eval b.w R b.T (v (a 0)) f g H := by
    let s := ghNormBlockVals 10 n v
    have back i : s (old i) = v i := gh_norm_block_old n v i
    have front i : s (new i) = n i := gh_norm_block_name n v i
    have slots' : s ∘ (old ∘ a) = fun i=>[s ((old ∘ a) 0),f,g].get i := by
      have lhs : s ∘ (old ∘ a) = v ∘ a := funext (fun i=>back (a i))
      rw [lhs,slots];exact congrArg (fun (x' : M.Domain) (i : Fin 3)=>[x',f,g].get i) (back (a 0)).symm
    have bound := gh_norm_concrete_raw_at Z bs dc idx ad hr arith eval (old ∘ a)
      (old p) (old q) new (old ∘ u) s ((back p).trans vf) ((back q).trans vg)
      (gh_norm_block_real n v nr vr) slots' (fun i=>by rw [Function.comp_apply,back];exact names i)
    have vx : s ((old ∘ a) 0)=v (a 0) := back _
    rw [vx] at bound
    refine bound.trans ?_
    constructor
    · rintro ⟨T,L,G,o,sh,down,pass⟩
      exact ⟨T,L,G,o,same_names front sh,down,pass⟩
    · rintro ⟨T,L,G,o,sh,down,pass⟩
      exact ⟨T,L,G,o,same_names (fun i=>(front i).symm) sh,down,pass⟩
  constructor
  · rintro ⟨n,nr,h⟩
    obtain ⟨T,L,G,o,s,cone,pass⟩ := (matrix n nr).mp h
    exact ⟨o 1,o 4,o 6,gh_norm_shape_inhabits_raw Z bs.reals hr nr eval s cone pass⟩
  · rintro ⟨B,β,t,raw⟩
    obtain ⟨pass,n,T,L,G,o,nr,s,_,_,_,cone⟩ := (gh_norm_raw_key_named_iff Z bs hr eval).mp raw
    exact ⟨n,nr,(matrix n nr).mpr ⟨T,L,G,o,s,cone,pass⟩⟩

#print axioms gh_norm_raw_exists_exact
end UltimateL.Intro.RankMarker