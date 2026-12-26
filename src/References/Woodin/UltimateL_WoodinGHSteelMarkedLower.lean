import UltimateL_WoodinGHSteelMarkedParameters
import UltimateL_WoodinGHSteelTrangOldThreshold
/-! Conditional application of Steel, Derived Model Theorem, §§6.3–6.8.
The old-model witness premise is explicit: no descent of a new-model
witness is inferred merely from agreement on reals. -/
namespace UltimateL.Intro.RankMarker.SteelMarked
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private noncomputable def isOmega4 : Kh_form_m 4 :=
  Kh_form_m.of_formula_l (omega0_m (.bound 3)) (omega0_m_freeClosed _ rfl)

noncomputable def fixedSentence (b : Fin 3 → Bool → Bool) : HcTwoFormula 0 :=
  .existsE (.existsE (.existsE (.existsE
    (.conj (two false isOmega4)
     (.conj (mark 3 0 (b 0)) (.conj (mark 3 1 (b 1)) (.conj (mark 3 2 (b 2))
      (two true (inHC (ghTraceReal decode decode_closed) (fun i => [0,1,2].get i) 3)))))))))

private def names (x f g : M.Domain) : Fin 3 → M.Domain := fun j => [x,f,g].get j

set_option maxHeartbeats 800000 in
set_option backward.isDefEq.respectTransparency false in
include Z in
theorem fixedSentence_read {w R A x f g : M.Domain} (real : Baire_d J w R)
    (sub : M.MemberSubset A R) (tri : IsTri A x f g) (E) :
    (fixedSentence (fun i => shape A w (names x f g i))).truth (Kh_counted_d w) A E Fin.elim0 ↔
      GhFixedGoal (M:=M) x f g E R := by
  have wa := (gh_counted_omega_reals Z real.1).1
  have xa := (tri x).mpr (Or.inl rfl)
  have fa := (tri f).mpr (Or.inr (Or.inl rfl))
  have ga := (tri g).mpr (Or.inr (Or.inr rfl))
  have counted a (aa : M.mem a A) := (gh_counted_omega_reals Z real.1).2 a (fn0_of_function_l K ((real.2 _).mp (sub a aa)))
  let vv (a b c d : M.Domain) : Fin 4 → M.Domain :=
    Fin.cases a (Fin.cases b (Fin.cases c (Fin.cases d Fin.elim0)))
  have ws a b c d (ah : Kh_counted_d w a) (bh : Kh_counted_d w b) (ch : Kh_counted_d w c) (dh : Kh_counted_d w d) :
      ∀ j, Kh_counted_d w (vv a b c d j) := Fin.cases ah (Fin.cases bh (Fin.cases ch (Fin.cases dh (fun j => j.elim0))))
  have omega a b c d (h : ∀ j, Kh_counted_d w (vv a b c d j)) :
      (two false isOmega4).truth (Kh_counted_d w) A E (vv a b c d) ↔ d=w := by
    exact (two_read ..).trans ((kh_delta0_truth_l Z.1 A gh_hc_trans _ _ (omega0_delta_l _) _ h wa).trans
      ((omega0_sat_l Z.1 (⟨vv a b c d,fun _ => w⟩ : Env M 4) (.bound 3)).trans (omega0_iff_l (ZF.models_kpi_l Z) real.1)))
  have ow := ws x f g w (counted x xa) (counted f fa) (counted g ga) wa
  have rd : (two true (inHC (ghTraceReal decode decode_closed) (fun i : Fin 3 => [0,1,2].get i) 3)).truth
        (Kh_counted_d w) A E (vv x f g w) ↔ GhFixedGoal (M:=M) x f g E R := by
    have eqv : vv x f g w ∘ (fun i : Fin 3 => ([0,1,2] : List (Fin 4)).get i) = names x f g :=
      funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    exact (two_read ..).trans ((inHC_read (E:=E) Z real _ _ 3 (vv x f g w) rfl ow).trans
      (Iff.of_eq (congrArg (Rt_truth_d E R (ghTraceReal decode decode_closed)) eqv)))
  constructor
  · rintro ⟨d,dh,c,ch,b,bh,a,ah,om,px,pf,pg,last⟩
    have h := ws a b c d ah bh ch dh
    obtain rfl : d=w := (omega a b c d h).mp om
    obtain rfl : a=x := (mark_read Z real sub tri xa 3 0 (vv a b c d) rfl h E).mp px
    obtain rfl : b=f := (mark_read Z real sub tri fa 3 1 (vv a b c d) rfl h E).mp pf
    obtain rfl : c=g := (mark_read Z real sub tri ga 3 2 (vv a b c d) rfl h E).mp pg
    exact rd.mp last
  · intro pass
    exact ⟨w,wa,g,counted g ga,f,counted f fa,x,counted x xa,(omega _ _ _ _ ow).mpr rfl,
      (mark_read Z real sub tri xa 3 0 _ rfl ow E).mpr rfl,
      (mark_read Z real sub tri fa 3 1 _ rfl ow E).mpr rfl,
      (mark_read Z real sub tri ga 3 2 _ rfl ow E).mpr rfl,rd.mpr pass⟩

include Z in
/-- The A used as the first predicate is actually a finite SCS set. No
ordinal definability of x,f,g, or of the old oracle, is assumed. -/
theorem finite_parameter_scs {w R θ x f g : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R) :
    ∃ A, IsTri A x f g ∧ M.MemberSubset A R ∧ GhTwoSuslin Z w R A := by
  obtainₛ A,law := ⟪z ∈ R | z = x ∨ z = f ∨ z = g⟫
  have tri : IsTri A x f g := fun a => (law a).trans ⟨And.right, fun eq => ⟨by
    rcases eq with rfl|rfl|rfl <;> assumption,eq⟩⟩
  have sub : M.MemberSubset A R := fun a h => ((law a).mp h).1
  have pc (r : M.Domain) (hr : M.mem r R) : GhPointclass Z w R θ (fun a => a=r) := by
    obtainₛ S,ss := ⟪{r}⟫
    refine gh_pc_closed Z real ad dc th (gh_pc_unconditional_top Z real ad dc th) (A:=S) (fun a _ => ss a) ?_
    intro a af appro
    apply af.ext_l Z.1 (fn0_of_function_l K ((real.2 r).mp hr))
    intro i iw
    obtain ⟨n,s,sn⟩ := real.1.1.2 i iw
    obtain ⟨v,_,near,rfl⟩ := appro n sn
    obtain ⟨d,_,id⟩ := af.2.1 i iw
    exact ⟨d,id,(near i s.predecessor_mem d).mp id⟩
  have p := gh_pc_or Z real ad dc th (pc x xr) (gh_pc_or Z real ad dc th (pc f fr) (pc g gr))
  exact ⟨A,tri,sub,gh_two_suslin_of_presented Z real ad dc th (gh_presented_of_pc Z real sub
    (gh_pc_congr Z p (fun a _ => (tri a).symm)))⟩

include Z in
/-- In a represented old derived model the only input needed from Steel is
Corollary 6.8 on *closed HC sentences*. In particular no parameter-preserving
version, new-to-old elementarity, or scale theorem is an extra hypothesis. -/
theorem fixed_of_steel68 {w R θ x f g : M.Domain} (real : Baire_d J w R)
    (ad : AD_d J) (dc : Dc_d J w) (th : Theta J R θ)
    (xr : M.mem x R) (fr : M.mem f R) (gr : M.mem g R)
    (steel : ∀ A, GhTwoSuslin Z w R A → ∀ p : HcTwoFormula 0,
      (∃ E, M.MemberSubset E R ∧ p.truth (Kh_counted_d w) A E Fin.elim0) →
        ∃ E, GhTwoSuslin Z w R E ∧ p.truth (Kh_counted_d w) A E Fin.elim0) :
    GhMarkedSCSBasis Z w R x f g := by
  obtain ⟨A,tri,sub,scs⟩ := finite_parameter_scs Z real ad dc th xr fr gr
  let p := fixedSentence (fun i => shape A w (names x f g i))
  have read E := fixedSentence_read Z real sub tri E
  rintro ⟨E,er,ok⟩
  obtain ⟨F,fs,pass⟩ := steel A scs p ⟨E,er,(read E).mpr ok⟩
  exact ⟨F,(read F).mp pass,fs⟩

#print axioms fixedSentence_read
#print axioms finite_parameter_scs
#print axioms fixed_of_steel68
end UltimateL.Intro.RankMarker.SteelMarked
