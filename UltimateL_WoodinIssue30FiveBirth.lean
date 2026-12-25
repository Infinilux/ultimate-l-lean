import UltimateL_WoodinIssue30TrueBirth
/-!
# From the actual left window to a genuine bounded birth

The output set is exactly d(E), not a copy chosen only up to Wadge
degree. It satisfies the old test on the actual set R*, even if the
endpoint has further reals.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
variable {M : Structure.{0}} (C : M.Models ZFC) {w Λ V b X Y pack : M.Domain}
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
open Symmetric Window
variable {X₀ B S : M.Domain} {H : M.Domain → Prop}
local_alias "T" => extension_l M Z B S B H
variable (hw : M.IsOmega w) (lim : M.IsLimitOrdinal Λ) (wl : M.mem w Λ)
  (cof : Unbounded C Λ) (ψ : Rt_form_m 4)
  (L : Levy Z w Λ X₀ B S) (orig : Generic_d M B S B H)
  (j : FullMap M T) (ground : ∀ z, Gval_d M B S B H z (j.map z))
  (s p x f g : M.Domain)
  {D : Structure.{0}} (zd : D.Models ZF) (d : FullMap D T) (m : Env D 10)
  (old : Formula.satisfies m (fromLeft_m ψ))
  (origR : ReadsStar C w Λ B S H (d.map (m.bound 3)))
  (tree : d.map (m.bound 2) = j.map s)
  (cond : d.map (m.bound 4) = j.map p) (px : d.map (m.bound 5) = j.map x)
  (pf : d.map (m.bound 6) = j.map f) (pg : d.map (m.bound 7) = j.map g)
local_alias "τ" => issue30FiniteSchema ψ
local_alias "σ" => issue30PointedSchema τ
local_alias "addr" => issue30AddressSchema τ
local_alias "target" => issue30PositionSchema issue30VirtualSchema addr

local_alias "χ" => issue30VirtualReadSchema ψ
local_alias "row₅" => issue30Args p s x f g




local_alias "zT" => preserves_zf_l (Levy.poset Z L) Z orig
local_alias "J" => kp_pair_l (ZF.modelsKP zT)
local_alias "E" => d.map (m.bound 9)
local_alias "Rstar" => d.map (m.bound 3)

open RankMarker OrdinaryMeasures

theorem full_goal {U V : Structure.{0}} (e : FullMap U V)
    (a b c A R : U.Domain) :
    GhFixedGoal (M:=U) a b c A R ↔ GhFixedGoal (M:=V) (e.map a) (e.map b) (e.map c)
      (e.map A) (e.map R) := by
  unfold GhFixedGoal
  rw [rt_truth_of_full_real_set e]
  have eq : e.map ∘ (fun t : Fin 3 => [a,b,c].get t) =
      (fun t => [e.map a,e.map b,e.map c].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => t.elim0))))
  rw [eq]
  exact Iff.rfl

include zd old px pf pg in
theorem original_goal :
    GhFixedGoal (M:=T) (j.map x) (j.map f) (j.map g) E Rstar := by
  obtain ⟨_,baire,_,_,_,win⟩ := (fromLeft_sat_l ψ zd m).mp old
  have hit := ((issue30_psi_identified zd _ _ win win).2.2 _ _ baire).2
  rw [←px,←pf,←pg]
  exact (full_goal d _ _ _ _ _).mp hit

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2000000 in
theorem birth_of_five :
    RStarHomBirth C L orig (e:=j) E ∧ GhFixedGoal (M:=T) (j.map x) (j.map f) (j.map g) E Rstar := by
  obtain ⟨R,baire⟩ := baire_exists_l I Z hw
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,Ω,Q,F,V,W,oo,pair,all,both⟩ :=
    actual_star_pair C hw lim wl cof ψ L orig j ground s p x f g zd d m old
      origR tree cond px pf pg baire
  exact ⟨actual_birth C hw lim wl L orig j ground oo pair all (fun y => (both y).1),
    original_goal C ψ j x f g zd d m old px pf pg⟩

local notation "Stage" => OrdinaryHCStage (w:=w) (δ:=Λ) C j

include hw lim wl cof L orig ground zd old origR tree cond px pf pg in
set_option maxHeartbeats 2400000 in
theorem signed_birth_of_five :
    ∃ t : Stage, ∃ Ω Q F V W R A : t.model.Domain,
      t.model.IsOrdinal Ω ∧ t.model.MemberSubset A R ∧
      GroundPair (ZFC.models_zf_l t.zfc) (t.j.map w) R A Ω Q F V W ∧
      SmallComplement (ZFC.models_zf_l t.zfc) (t.j.map Λ) (t.j.map w) Q F V W ∧
      (∀ y, T.mem y E ↔ StageProjectionUnion t Q F V y) ∧
      (∀ y, T.mem y Rstar ∧ ¬ T.mem y E ↔ StageProjectionUnion t Q F W y) := by
  obtain ⟨R,baire⟩ := baire_exists_l I Z hw
  obtain ⟨_,_,A,_,_,_,_,_,sub,_,_,_,Ω,Q,F,V,W,oo,pair,all,both⟩ :=
    actual_star_pair C hw lim wl cof ψ L orig j ground s p x f g zd d m old
      origR tree cond px pf pg baire
  obtain ⟨t,onto⟩ := zero_stage C hw lim wl L orig j ground
  have el : Elementary t.j.map :=
    fun φ _ ρ => formula_image_l t.j.map onto (fun _ _ => t.j.mem.symm) φ ρ
  have lifted := (image_ground_pair C t.zfc el).mp pair
  have os := image_ordinal_l t.j.map t.j.inj t.j.full Z.1
    (fun _ => KP.mem_minimal_exists_d (ZF.modelsKP (ZFC.models_zf_l t.zfc))) oo
  have sub' : t.model.MemberSubset (t.j.map A) (t.j.map R) := by
    intro y hy
    obtain ⟨a,ha,rfl⟩ := (t.j.full A y).mp hy
    exact t.j.mem.mpr (sub a ha)
  refine ⟨t,t.j.map Ω,t.j.map Q,t.j.map F,t.j.map V,t.j.map W,t.j.map R,t.j.map A,
    os,sub',lifted,small_onto C t.zfc t.j onto all,?_,?_⟩
  · intro y
    rw [stage_projection_eq_rstar C L orig ground hw lim.1 t pair.2.1 pair.2.2.1
      lifted.2.2.2.1 y,t.square]
    exact (both y).1
  · intro y
    rw [stage_projection_eq_rstar C L orig ground hw lim.1 t pair.2.1 pair.2.2.1
      lifted.2.2.2.2.1 y,t.square]
    exact (both y).2

#print axioms original_goal
#print axioms birth_of_five
#print axioms signed_birth_of_five
end UltimateL.Intro.WeakCollapse.Steel66
