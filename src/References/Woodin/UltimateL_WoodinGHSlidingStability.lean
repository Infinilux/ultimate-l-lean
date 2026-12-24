import UltimateL_WoodinGHSlidingPositive

/-! Any actual positive Sigma-one query over a true transitive Jensen
limit is already true at all sufficiently high lower stages for the
same parameters and witness. Every positive lower instance lifts.
The local hulls need not themselves be transitive. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Internal
open UltimateL.Intro.Remark44.Bounded

variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K₁" => ZF.models_kpi_l Z
variable {S U β : M.Domain}

private theorem formula_positive_up {C : M.Domain}
    (trC : M.TransitiveSet C) (trU : M.TransitiveSet U)
    (sub : M.MemberSubset C U) (sC : M.mem S C) (sU : M.mem S U)
    {n} {p : Formula 1 n} (h : GhPositive p) :
    ∀ ρ : Env (rt_model_l C ⟨⟨S,sC⟩⟩) n,
      Formula.satisfies ρ p →
      Formula.satisfies (image_env_l (ghHullInc sub ⟨⟨S,sC⟩⟩ ⟨⟨S,sU⟩⟩) ρ) p := by
  induction h with
  | bounded h =>
    intro ρ yes
    exact (rt_model_delta_l trU _ h _).mpr ((rt_model_delta_l trC _ h _).mp yes)
  | existsE _ ih =>
    intro ρ yes
    obtain ⟨x,hx⟩ := (Formula.satisfies_exists_iff ..).mp yes
    refine (Formula.satisfies_exists_iff ..).mpr ⟨ghHullInc sub ⟨⟨S,sC⟩⟩ ⟨⟨S,sU⟩⟩ x,?_⟩
    have eq := image_env_push_l (ghHullInc sub ⟨⟨S,sC⟩⟩ ⟨⟨S,sU⟩⟩) ρ x
    exact eq ▸ ih (ρ.push x) hx
  | conj _ _ ih jh =>
    intro ρ yes
    obtain ⟨lp,rp⟩ := (Formula.satisfies_conj_iff ..).mp yes
    exact (Formula.satisfies_conj_iff ..).mpr ⟨ih ρ lp,jh ρ rp⟩

private theorem formula_positive_support (trU : M.TransitiveSet U) (sU : M.mem S U)
    {n} {p : Formula 1 n} (h : GhPositive p) (cl : p.FreeClosed) :
    ∀ ρ : Env (rt_model_l U ⟨⟨S,sU⟩⟩) n, Formula.satisfies ρ p →
      ∃ L : List M.Domain, (∀ x ∈ L, M.mem x U) ∧
        ∀ C, M.TransitiveSet C → ∀ sC : M.mem S C, (∀ a ∈ L, M.mem a C) →
          ∀ σ : Env (rt_model_l C ⟨⟨S,sC⟩⟩) n,
            (∀ i, (σ.bound i).val = (ρ.bound i).val) → Formula.satisfies σ p := by
  induction h with
  | @bounded n p h =>
    intro ρ yes
    refine ⟨List.nil,fun _ ha => (List.not_mem_nil ha).elim,?_⟩
    intro C tc sc _ σ same
    let σM : Env M n := image_env_l Subtype.val σ
    let ρM : Env M n := image_env_l Subtype.val ρ
    have norm := Formula.closed_env_l p cl (ρ := σM) (η := ρM) (funext same)
    exact (rt_model_delta_l tc _ h _).mpr (norm.mpr ((rt_model_delta_l trU _ h _).mp yes))
  | existsE _ ih =>
    intro ρ yes
    obtain ⟨y,hy⟩ := (Formula.satisfies_exists_iff ..).mp yes
    obtain ⟨L,inU,hold⟩ := ih cl (ρ.push y) hy
    refine ⟨y.val :: L,?_ ,?_⟩
    · intro x hx
      rcases List.mem_cons.mp hx with rfl|rest
      · exact y.property
      exact inU x rest
    intro C tc sc all σ eq
    have yc := all y.val (List.mem_cons_self ..)
    refine (Formula.satisfies_exists_iff ..).mpr ⟨⟨y.val,yc⟩,?_⟩
    exact hold C tc sc (fun x hx => all x (List.mem_cons_of_mem _ hx)) (σ.push ⟨y.val,yc⟩)
      (Fin.cases rfl (fun i => eq i))
  | conj _ _ ih jh =>
    intro ρ yes
    obtain ⟨lp,rp⟩ := (Formula.satisfies_conj_iff ..).mp yes
    obtain ⟨L,lU,lC⟩ := ih cl.1 ρ lp
    obtain ⟨K,kU,kC⟩ := jh cl.2 ρ rp
    refine ⟨L ++ K,fun x hx => (List.mem_append.mp hx).elim (lU x) (kU x),?_⟩
    intro C tc sc all σ eq
    exact (Formula.satisfies_conj_iff ..).mpr
      ⟨lC C tc sc (fun x hx => all x (List.mem_append_left _ hx)) σ eq,
        kC C tc sc (fun x hx => all x (List.mem_append_right _ hx)) σ eq⟩

include Z in
set_option maxHeartbeats 1300000 in
theorem gh_positive_query_stable {n} {q : UnarySchema n} (h : GhPositiveQuery q)
    (lim : M.IsLimitOrdinal β) (trS : M.TransitiveSet S) (up : Ja_d S β U) (sU : M.mem S U) :
    GhStageQueryStability q sU β := by
  obtain ⟨p,pc,pos,read⟩ := h
  have tu := ja_transitive_l S K₁ trS up.2
  constructor
  · intro d C db jc sc v y hC
    obtain ⟨vC,yc,truth⟩ := hC
    let ρC : Env (rt_model_l C ⟨⟨S,sc⟩⟩) n := ⟨fun i => ⟨v i,vC i⟩,fun _ => ⟨S,sc⟩⟩
    have sub := ja_mono_l S K₁ (lim.1.transitive d db) jc.2 up.2
    have forward := formula_positive_up (ja_transitive_l S K₁ trS jc.2) tu sub sc sU pos
      (ρC.push ⟨y,yc⟩) ((read _ ρC _).mp truth)
    refine ⟨fun i => sub _ (vC i),sub _ yc,(read _ _ _).mpr ?_⟩
    exact (Formula.closed_env_l p pc (funext (Fin.cases rfl (fun _ => rfl)))).mp forward
  intro v y hU
  obtain ⟨vU,yu,truth⟩ := hU
  let ρU : Env (rt_model_l U ⟨⟨S,sU⟩⟩) n := ⟨fun i => ⟨v i,vU i⟩,fun _ => ⟨S,sU⟩⟩
  obtain ⟨L,inU,hold⟩ := formula_positive_support tu sU pos pc (ρU.push ⟨y,yu⟩) ((read _ ρU _).mp truth)
  let support := y :: (List.ofFn v ++ L)
  have suppU : ∀ x ∈ support, M.mem x U := by
    intro x hx
    rcases List.mem_cons.mp hx with rfl|tail
    · exact yu
    rcases List.mem_append.mp tail with fromV|fromL
    · obtain ⟨i,rfl⟩ := List.mem_ofFn.mp fromV
      exact vU i
    exact inU x fromL
  obtain ⟨a,ab,V,jv,carry⟩ := gh_carry_finite Z lim up support suppU
  refine ⟨a,ab,?_⟩
  intro d C db ad jc sc
  have sub := ja_mono_l S K₁ ((lim.1.mem db).transitive a ad) jv.2 jc.2
  have hC := carry C sub
  have yc := hC y (List.mem_cons_self ..)
  have vC i := hC (v i) (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_ofFn.mpr ⟨i,rfl⟩)))
  let ρC : Env (rt_model_l C ⟨⟨S,sc⟩⟩) n := ⟨fun i => ⟨v i,vC i⟩,fun _ => ⟨S,sc⟩⟩
  refine ⟨vC,yc,(read _ ρC _).mpr ?_⟩
  exact hold C (ja_transitive_l S K₁ trS jc.2) sc
    (fun x hx => hC x (List.mem_cons_of_mem _ (List.mem_append_right _ hx))) (ρC.push ⟨y,yc⟩) (Fin.cases rfl (fun _ => rfl))

#print axioms gh_positive_query_stable
end UltimateL.Intro.RankMarker
