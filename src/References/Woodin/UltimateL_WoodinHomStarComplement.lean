import UltimateL_WoodinHomStarUnion

/-! # Complement an actual bounded Wilson witness in place

A complement uses the same birth stage, not a new application of
the theorem that fully universally Baire sets have bounded witnesses.
The two literal stage projections are interchanged. In particular this
does not use or prove Hom* ⊆ Γ in the full collapse. -/
namespace UltimateL.Intro.WeakCollapse.OrdinaryMeasures
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

-- Reflect the swapped cover into the forcing relation with the swapped
-- check names; just commuting old projections would not suffice.
include C in
private theorem swap_forced_cover {P U w Y F T S : M.Domain}
    (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    (O : Cond_order_d M P U P) (cover : Cr_force_cover_d (M:=M) P U w Y F T S) :
    Cr_force_cover_d (M:=M) P U w Y F S T := by
  intro p hp _
  let fields : Fin 5 → M.Domain := fun n => [w,Y,F,S,T].get n
  obtain ⟨τ,ck⟩ := Classical.axiomOfChoice (fun n => (zf_check_l M Z hp (fields n)).imp fun _ h => h.1)
  have names n := check_name_l M (check_range_l M Z) hp (ck n)
  refine ⟨τ,ck,forces_countable C O count cr_tree_total_m cr_tree_total_m_freeClosed τ names hp ?_⟩
  intro G g gp η values
  obtain ⟨k,checks,_,_⟩ := check_map_l O Z g gp
  have kg x := (gval_check_map_l O Z g gp k checks x (k x)).mpr rfl
  have total := Cr_force_cover_d.truth_l C cover O g k kg
  have same n : η.bound n = k (fields n) := qval_unique_l (values n) (checks _ _ (ck n))
  have eq : η.bound = fun n => [k w,k Y,k F,k S,k T].get n :=
    funext (Fin.cases (same 0) (Fin.cases (same 1) (Fin.cases (same 2)
      (Fin.cases (same 3) (Fin.cases (same 4) (fun n => n.elim0))))))
  apply (cr_tree_total_sat_l (preserves_zf_l O Z g) η).mpr
  rw [eq]
  exact fun x hx => ((total x hx).elim Or.inr Or.inl)

variable {w δ K P U : M.Domain} {G : M.Domain → Prop}
    (hi : Levy Z w δ K P U) (g : Generic_d M P U P G)
local_alias "E" => extension_l M Z P U P G
local_alias "ZE" => preserves_zf_l (Levy.poset Z hi) Z g
variable (e : FullMap M E)
local notation "Birth" => HomStarWitness (C:=C) (w:=w) (δ:=δ) (e:=e)

/-- Closure under relative complement for any full-collapse set with an
actual signed Wilson witness. No regularity or large-cardinal premise
is needed for flipping an already supplied pair. -/
theorem hom_star_complement (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {R A B : E.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) R)
    (complement : ∀ x, E.mem x B ↔ E.mem x R ∧ ¬ E.mem x A)
    (h : Birth A) : Birth B := by
  classical
  obtain ⟨s,Ω,Q,F,T,S,R₀,X,ord,_,pair,all,pos,neg⟩ := h
  let W := ZFC.models_zf_l s.zfc
  obtain ⟨X',diff⟩ := KP.difference_exists_d (ZF.modelsKP W) X R₀
  obtain ⟨old,cart,words,tr,ts,read⟩ := pair
  have localPair : GroundPair W (s.j.map w) R₀ X' Ω Q F S T := by
    refine ⟨old,cart,words,ts,tr,fun y fy => ?_⟩
    have yr := (old.2 y).mpr (fn0_function_l (ZF.modelsKP W) fy)
    have flip : s.model.mem y X' ↔ ¬ s.model.mem y X := (diff y).trans (and_iff_right yr)
    exact ⟨(read y fy).2.trans flip.symm,(read y fy).1.trans
      ((not_congr flip).trans Classical.not_not).symm⟩
  refine ⟨s,Ω,Q,F,S,T,R₀,X',ord,fun y hy => ((diff y).mp hy).1,localPair,?_,?_,?_⟩
  · intro V O sz ordV
    obtain ⟨u,onto⟩ := count
    have cnt := extension_countable_l (B:=s.P₀) (R:=s.R₀) (z:=s.P₀)
      (G:=fun p => M.mem p s.P₀ ∧ G p) Z u onto
    have cov := force_cover_of_complement W ordV
      ((qComplements_iff V O _ Q F T S).mp (all V O sz ordV))
    exact (qComplements_iff V O _ Q F S T).mpr
      (force_complement s.zfc ordV localPair (swap_forced_cover s.zfc cnt ordV cov))
  · intro x
    constructor
    · intro xb
      obtain ⟨hx,xa⟩ := (complement x).mp xb
      exact (neg x (fn0_of_function_l (ZF.modelsKP ZE) ((real.2 x).mp hx))).mp xa
    · intro hs
      obtain ⟨t,_,_,_,y,fy,eq,_⟩ := id hs
      have fx : Fn0_d (e.map w) (e.map w) x := eq ▸ t.square w ▸
        image_fn0_weak_l (ZF.modelsKP (ZFC.models_zf_l t.zfc)) ZE.1 t.i.map t.i.inj t.i.full fy
      exact (complement x).mpr ⟨(real.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) fx),(neg x fx).mpr hs⟩
  · intro x fx
    have xr := (real.2 x).mpr (fn0_function_l (ZF.modelsKP ZE) fx)
    have flip := (complement x).trans (and_iff_right xr)
    exact ((not_congr flip).trans Classical.not_not).trans (pos x)

/-- A source construction can establish either polarity of a real
query. No complementability of UB sets in the final model is assumed. -/
theorem hom_star_complement_iff (count : ∃ f : Nat → M.Domain, Function.Surjective f)
    {R A B : E.Domain} (real : Baire_d (kp_pair_l (ZF.modelsKP ZE)) (e.map w) R)
    (subA : E.MemberSubset A R)
    (complement : ∀ x, E.mem x B ↔ E.mem x R ∧ ¬ E.mem x A) : Birth A ↔ Birth B := by
  constructor
  · exact hom_star_complement C hi g e count real complement
  · apply hom_star_complement C hi g e count real
    intro x
    constructor
    · intro xa
      exact ⟨subA x xa,fun xb => ((complement x).mp xb).2 xa⟩
    · rintro ⟨xr,nb⟩
      exact Classical.byContradiction (fun na => nb ((complement x).mpr ⟨xr,na⟩))

#print axioms hom_star_complement
#print axioms hom_star_complement_iff
end UltimateL.Intro.WeakCollapse.OrdinaryMeasures
