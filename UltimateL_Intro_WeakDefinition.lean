import UltimateL_Intro_WeakParameters

/-!
# Reduction to finite sequences of universally Baire parameters

For N = L(Γ,ℝ) every element of N is OD in N from Γ and a sequence
of elements of Γ, finite in N. This uses only that Γ contains ℝ and
all singletons of reals, and that its members are sets of reals.
In particular we do not assume Γ computes to the same family in N.
-/

namespace UltimateL.Intro.WeakCollapse
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {w R Γ A X τ f S x : M.Domain}
variable (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)


section Parameters
variable (p : Parameters (M := M) R Γ)
include p

include Z in
theorem Parameters.real_parameter (hx : M.mem x R) : Op_d (M := M) Γ x := by
  obtain ⟨B,hB,single⟩ := p.singles x hx
  let φ : UnarySchema 1 := {code := closedₛ .mem .newest (.bound 1)}
  let ρ : Env M 1 := ⟨fun _ => B,fun _ => B⟩
  exact oa_unique_l Z true Γ φ ρ (fun _ => op_member_l Z hB) (fun y => by
    simp only [schema_read,φ]
    exact single y)

theorem Parameters.hereditary (hr : Baire_d I w R) :
    Ha_d (M := M) true Γ Γ := by
  apply ha_of_members_l Z (oa_parameter_l Z true Γ)
  intro A' hA
  apply ha_of_members_l Z (op_member_l Z hA)
  intro r h
  have xr := p.subsets A' hA r h
  apply ha_of_members_l Z (p.real_parameter Z xr)
  intro t ht
  obtain ⟨i,hi,j,hj,k⟩ := (fn0_of_function_l (ZF.modelsKP Z) ((hr.2 r).mp xr)).1 t ht
  exact ha_kpair_l Z (ha_ordinal_l Z true Γ (hr.1.members_areOrdinals (ZF.modelsKP Z) i hi))
    (ha_ordinal_l Z true Γ (hr.1.members_areOrdinals (ZF.modelsKP Z) j hj)) k

theorem Parameters.relative_op (hr : Baire_d I w R) (seed : Seed (M := M) Γ R S)
    (hx : La_d S x) : Op_d (M := M) Γ x := by
  obtain ⟨q,hq,tc⟩ := seed
  have hg := p.hereditary Z hr
  obtain ⟨d,hd,dp⟩ := ha_pair_l Z hg (ha_trans_l hg p.all)
  obtain rfl := Z.1.eq_of_same_members d q fun t => (dp t).trans (hq t).symm
  have hS := ha_tc_closed_l Z hd tc
  obtain ⟨α,Y,layer,xy⟩ := hx
  exact ja_op_l Z layer.1 (ha_oa_l hS) (fun _ h => ha_oa_l (ha_trans_l hS h)) layer.2 _ xy

end Parameters

section Inner
variable {N : Structure.{v}} (ZN : N.Models ZF) {e : N.Domain → M.Domain} (inner : Im_d e)
    {b r a t : N.Domain}
include inner

theorem Parameters.pull (h : Parameters (M := M) (e r) (e b)) :
    Parameters (M := N) r b := by
  let i : FullMap N M := ⟨e,inner.inj,inner.full⟩
  refine ⟨i.mem.mp h.all,?_,?_⟩
  · intro s hs x' hx
    exact i.mem.mp (h.subsets _ (i.mem.mpr hs) _ (i.mem.mpr hx))
  · intro x' hx
    obtain ⟨B,hB,sing⟩ := h.singles _ (i.mem.mpr hx)
    obtain ⟨q,hq,rfl⟩ := (inner.full _ _).mp hB
    exact ⟨q,hq,fun y => i.mem.symm.trans ((sing _).trans ⟨fun z => inner.inj z,congrArg e⟩)⟩

include ZN in
theorem inner_parameters (real : Baire_d I w (e r)) (good : TopGamma (M := M) w (e r) (e b))
    (seed : Seed (M := N) b r t) (h : La_d (e t) (e a)) : Op_d (M := N) b a := by
  let K := ZF.models_kpi_l Z
  let L := ZF.models_kpi_l ZN
  let i : FullMap N M := ⟨e,inner.inj,inner.full⟩
  have ord := @KP.kp_ord_image_l _ _ (ZF.modelsKP ZN) (ZF.modelsKP Z) e inner.inj inner.full
  obtain ⟨y,hy,ey⟩ := relative_member K L K (FullMap.identity M) i
    (fun α ha => by
      obtain ⟨β,hb⟩ := inner.ord _ ha
      exact ⟨β,ord.mpr (hb.symm ▸ ha),hb.symm⟩)
    (S := e t) (T := t) rfl h
  obtain ⟨_,hr⟩ := Wadge.reflect_reals Z ZN inner (r := r) real
  have p := Parameters.pull inner (r := r) (b := b) (parameters Z real good)
  exact (inner.inj (show e y = e a from ey.symm)) ▸ (p.relative_op ZN hr seed hy)

end Inner

def gamma (s : Seed (M := M) Γ R S) : (relativeModel Z S).Domain :=
  ⟨Γ,s.contains_left Z⟩

theorem internal_op (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S) (a : (relativeModel Z S).Domain) :
    Op_d (M := relativeModel Z S) (gamma Z s) a := by
  let L := la_model_zf_l S Z s.transitive
  have j := la_inner_l Z s.transitive
  obtain ⟨t,h⟩ := seed_exists L (gamma Z s) (s.real Z)
  have eq : t.val = S := (h.image Z L j).unique Z s
  exact inner_parameters Z L j (r := s.real Z) (b := gamma Z s) (a := a) real good h (eq.symm ▸ a.property)

/-- A single internal ordinal and an internally finite list of UB sets
suffice. The evaluation is taken in L(Γ,ℝ) rather than in the ambient.
No assumption on its external well-foundedness or standardness of ω. -/
theorem internal_code (real : Baire_d I w R) (good : TopGamma (M := M) w R Γ)
    (s : Seed (M := M) Γ R S) (a : (relativeModel Z S).Domain) :
    let N := relativeModel Z S
    let W := la_model_zf_l S Z s.transitive
    let J := kp_pair_l (ZF.modelsKP W)
    ∃ v n b p q : N.Domain, N.IsOmega v ∧ N.mem n v ∧
      N.IsSetFunctionFromTo J b n (gamma Z s) ∧ KPair_d N p (gamma Z s) b ∧
      N.IsOrdinal q ∧ Ob_eval_d J q p a := by
  let W := la_model_zf_l S Z s.transitive
  let J := kp_pair_l (ZF.modelsKP W)
  obtain ⟨v,hv⟩ := ZF.exists_omega W
  obtain ⟨n,b,p,hn,fn,pair,h⟩ := (op_statement_l W hv).mp (internal_op Z real good s a)
  obtain ⟨q,hq⟩ := (ob_code_l J W).mp h
  exact ⟨v,n,b,p,q,hv,hn,fn,pair,hq.elim (fun _ e => od_eval_ordinal_l J W e.1),hq⟩

end UltimateL.Intro.WeakCollapse
