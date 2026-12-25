import UltimateL_Woodin44ConeRankOrder
import UltimateL_WoodinRankProfileOriginalModel
import YesMetaZFC.SetTheory.InnerModel.Relative.SeedAbsoluteness
import YesMetaZFC.SetTheory.InnerModel.OD.Brackets

/-! Native local OD component numbering for Chan--Jackson Case I.
Only one code for one homogeneous subset of each local class is needed.
The global Q is used to test homogeneity after reading the local
infinity-Borel definition. The local ordinal code uses the fixed
parameter p, never the generator d or the external whole class. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative
open UltimateL.Intro UltimateL.Sealing YesMetaZFC.Model.Forcing.Internal
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "Kp" => ZF.models_kpi_l Z
local_alias "J" => kp_pair_l K

set_predicate GhCjSeed / ghCjSeed_m (p x T) in M :=
  ⟪∃ B, pair_sat_l(B,p,x) ∧ tc_sat_l(B,T)⟫

set_predicate GhCjLocal / ghCjLocal_m (p x y) in M using K :=
  ⟪∃ T, GhCjSeed(p,x,T) ∧ la_sat_l(T,y)⟫

include Z in
theorem gh_cj_local_iff {p x T y : M.Domain} (sd : Seed (M:=M) p x T) :
    GhCjLocal (M:=M) p x y ↔ La_d T y := by
  refine ⟨fun h => ?_,fun h => ⟨T,sd,h⟩⟩
  obtain ⟨T',sd',hp⟩ := h
  exact ((show Seed (M:=M) p x T' from sd').unique Z sd) ▸ hp

include Z in
theorem gh_cj_local_self (p x : M.Domain) : GhCjLocal (M:=M) p x x := by
  obtain ⟨T,sd⟩ := seed_exists Z p x
  exact ⟨T,sd,sd.contains_right Z⟩

include Z in
theorem gh_cj_local_nesting {p x y : M.Domain} (h : GhCjLocal (M:=M) p y x) :
    ∀ z, GhCjLocal (M:=M) p x z → GhCjLocal (M:=M) p y z := by
  obtain ⟨S,ss⟩ := seed_exists Z p y
  obtain ⟨T,st⟩ := seed_exists Z p x
  let L := relativeModel Z S
  let W := la_model_zf_l S Z ss.transitive
  let e : FullMap L M := ⟨Subtype.val,(la_inner_l Z ss.transitive).inj,(la_inner_l Z ss.transitive).full⟩
  let p' : L.Domain := ⟨p,ss.contains_left Z⟩
  let x' : L.Domain := ⟨x,(gh_cj_local_iff Z ss).mp h⟩
  obtain ⟨t,seed⟩ := seed_exists W p' x'
  have up := seed.image Z W (e:=e.map) ⟨e.inj,e.full,fun a oa =>
    ⟨⟨a,la_ordinal_l S Kp ss.transitive oa⟩,rfl⟩⟩
  have eq : t.val=T := (show Seed (M:=M) p x t.val from up).unique Z st
  intro z hz
  exact (gh_cj_local_iff Z ss).mpr
    (la_seed_mono_l Z ss.transitive (eq ▸ t.property) ((gh_cj_local_iff Z st).mp hz))

@[irreducible] noncomputable def ghCjObEvalFormula : Formula 1 3 :=
  ob_eval_m (.bound 2) (.bound 1) .newest

theorem ghCjObEvalFormula_closed : ghCjObEvalFormula.FreeClosed := by
  rw [ghCjObEvalFormula]
  exact ob_eval_m_freeClosed _ _ _ rfl rfl rfl

theorem ghCjObEvalFormula_read {L : Structure.{0}} (W : L.Models ZF) (ρ : Env L 3) :
    Formula.satisfies ρ ghCjObEvalFormula ↔
      Ob_eval_d (kp_pair_l (ZF.modelsKP W)) (ρ.bound 2) (ρ.bound 1) (ρ.bound 0) := by
  rw [ghCjObEvalFormula]
  exact ob_eval_sat_l _ W.1 ρ (.bound 2) (.bound 1) .newest

noncomputable def ghCjLocEvalBase : Formula 1 4 :=
  .conj (la_m (.bound 0) (.bound 1)) (.conj (la_m (.bound 0) (.bound 2)) (.conj
    (la_m (.bound 0) (.bound 3))
    (la_rel_m ghCjObEvalFormula (.bound 0)
      (fun i : Fin 3 => [.bound 3,.bound 2,.bound 1].get i))))

theorem ghCjLocEvalBase_closed : ghCjLocEvalBase.FreeClosed := by
  refine ⟨la_m_freeClosed _ _ rfl rfl, la_m_freeClosed _ _ rfl rfl,
    la_m_freeClosed _ _ rfl rfl,?_⟩
  exact la_rel_closed_l _ ghCjObEvalFormula_closed _ _ rfl
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))

noncomputable def ghCjLocEval_m {n} (S q p A : Term n) : Formula 1 n :=
  ghCjLocEvalBase.bind (fun i => [S,q,p,A].get i)

theorem ghCjLocEval_m_freeClosed {n} (S q p A : Term n) (hS : S.freeSupport=[])
    (hq : q.freeSupport=[]) (hp : p.freeSupport=[]) (hA : A.freeSupport=[]) :
    (ghCjLocEval_m S q p A).FreeClosed :=
  (Definitional.Formula.freeClosed_bind_iff_of_closed _ (Fin.cases hS
    (Fin.cases hq (Fin.cases hp (Fin.cases hA (fun i => i.elim0))))) _).mpr ghCjLocEvalBase_closed

noncomputable def GhCjLocEval (S q p A : M.Domain) : Prop :=
  Formula.satisfies (⟨fun i => [S,q,p,A].get i,fun _ => S⟩ : Env M 4) ghCjLocEvalBase

theorem ghCjLocEval_sat_l {n} (ρ : Env M n) (S q p A : Term n) :
    Formula.satisfies ρ (ghCjLocEval_m S q p A) ↔ GhCjLocEval (S.eval ρ) (q.eval ρ) (p.eval ρ) (A.eval ρ) := by
  unfold GhCjLocEval ghCjLocEval_m
  rw [Formula.satisfies_bind]
  exact lr_env_congr_l _ ghCjLocEvalBase_closed _ _
    (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0)))))

set_option maxHeartbeats 1600000 in
theorem gh_cj_local_eval_read {S q p A : M.Domain} (tr : M.TransitiveSet S) :
    GhCjLocEval S q p A ↔
      ∃ (oq : La_d S q) (op : La_d S p) (oa : La_d S A),
        Ob_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z tr)))
          (⟨q,oq⟩ : (relativeModel Z S).Domain) ⟨p,op⟩ ⟨A,oa⟩ := by
  let ρ : Env M 4 := ⟨fun i => [S,q,p,A].get i,fun _ => S⟩
  have read : ∀ oq op oa, Formula.satisfies ρ
      (la_rel_m ghCjObEvalFormula (.bound 0)
        (fun i : Fin 3 => [.bound 3,.bound 2,.bound 1].get i)) ↔
      Ob_eval_d (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z tr)))
        (⟨q,oq⟩ : (relativeModel Z S).Domain) ⟨p,op⟩ ⟨A,oa⟩ := by
    intro oq op oa
    let W := la_model_zf_l S Z tr
    let η : Env (relativeModel Z S) 3 :=
      ⟨fun i => [⟨A,oa⟩,⟨p,op⟩,⟨q,oq⟩].get i,fun _ => ⟨p,op⟩⟩
    let φ := ghCjObEvalFormula
    have closed : φ.FreeClosed := ghCjObEvalFormula_closed
    have trn : Formula.satisfies ρ (la_rel_m φ (.bound 0)
        (fun i : Fin 3 => [.bound 3,.bound 2,.bound 1].get i)) ↔ Formula.satisfies η φ :=
      la_rel_sat_l Kp S tr φ closed η ρ (.bound 0)
        (fun i : Fin 3 => [.bound 3,.bound 2,.bound 1].get i) rfl
        (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun i => i.elim0))))
    have sat : Formula.satisfies η φ ↔ Ob_eval_d (kp_pair_l (ZF.modelsKP W))
      ⟨q,oq⟩ ⟨p,op⟩ ⟨A,oa⟩ := ghCjObEvalFormula_read W η
    exact trn.trans sat
  unfold GhCjLocEval ghCjLocEvalBase
  change Formula.satisfies ρ _ ↔ _
  simp only [Formula.satisfies_conj_iff,la_sat_l K]
  change La_d S q ∧ La_d S p ∧ La_d S A ∧ _ ↔ _
  exact ⟨fun ⟨oq,op,oa,h⟩ => ⟨oq,op,oa,(read oq op oa).mp h⟩,
    fun ⟨oq,op,oa,h⟩ => ⟨oq,op,oa,(read oq op oa).mpr h⟩⟩

#print axioms gh_cj_local_nesting
#print axioms gh_cj_local_eval_read
end UltimateL.Intro.RankMarker
