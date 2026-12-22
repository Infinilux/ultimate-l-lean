import UltimateL_SeedDelta

/-!
# Realizing the old ordinal δ, not merely j(δ)

An ordinal on the ground side lies below or at the corresponding
constant class in a transitive copy. The proof is by induction over
the externally well-founded ground, not by assuming j is full.
-/
namespace UltimateL.Seed
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Prelim UltimateL.Maximality UltimateL.Sealing UltimateL.CoveringInternal
open UltimateL.Intro

universe u
variable {M : Structure.{u}} (CM : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l CM
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {ω δ V P R : M.Domain} {G : M.Domain → Prop} {k : Kind}
    (tower : Tower I k ω δ V P R)
    (gen : Generic_d M P R P G)
local_alias "N" => ft_structure_l Z tower.graph gen
local_alias "CN" => ft_models_zfc_l CM tower.omega tower.rank tower.carrier.refines
  tower.graph gen
local_alias "IN" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l CN))
local_alias "D" => extension_l M Z P R P G

variable (wf : WellFounded M.mem)

include tower gen in
theorem constant_ordinal {x : M.Domain} {p : N.Domain}
    (ox : M.IsOrdinal x) (im : Ft_image_d Z tower.graph gen x p) :
    N.IsOrdinal p := by
  let ρ : Env M 1 := ⟨fun _ => x,fun _ => x⟩
  let η : Env N 1 := ⟨fun _ => p,fun _ => p⟩
  exact (Formula.satisfies_isOrdinal_iff η .newest).mp
    ((ft_project_elementary_l CM tower.omega tower.rank tower.carrier.refines
      tower.graph gen _ (Formula.isOrdinal_freeClosed .newest rfl) ρ η
      (fun _ => im)).mpr ((Formula.satisfies_isOrdinal_iff ρ .newest).mpr ox))

include tower gen wf in
theorem ordinal_comparison (i : FullMap N D) {x : M.Domain} {p : N.Domain}
    (ox : M.IsOrdinal x) (im : Ft_image_d Z tower.graph gen x p) :
    (∃ l : N.Domain, Gval_d M P R P G x (i.map l)) ∧
    ∀ l : N.Domain, Gval_d M P R P G x (i.map l) → N.MemberSubset l p := by
  obtain ⟨b,gb⟩ := gen.inhabited
  obtain ⟨e,ck,ef,ei⟩ := check_map_l tower.order Z gen gb
  have ev y := (gval_check_map_l tower.order Z gen gb e ck y (e y)).mpr rfl
  have kd := ZF.modelsKP (preserves_zf_l tower.order Z gen)
  have kn := ZF.modelsKP (ZFC.models_zf_l CN)
  have points (a : M.Domain) (ha : G a) : ∃ z, M.mem z a := by
    balance via [tower.carrier.refines.valid a (gen.proper a ha).1]
  have bound (a : M.Domain) (oa : M.IsOrdinal a) (q : N.Domain)
      (hq : Ft_image_d Z tower.graph gen a q) :
      D.MemberSubset (e a) (i.map q) ∧ (e a = i.map q ∨ D.mem (e a) (i.map q)) := by
    induction a using wf.induction generalizing q with
    | h a ih =>
      have oa' := (KP.kp_ord_image_l (ZF.modelsKP Z) kd e ei ef).mp oa
      have oq := (KP.kp_ord_image_l kn kd i.map i.inj i.full).mp (constant_ordinal CM tower gen oa hq)
      have sub : D.MemberSubset (e a) (i.map q) := by
        intro y hy
        obtain ⟨z,hz,rfl⟩ := (ef a y).mp hy
        obtain ⟨r,hr⟩ := ft_image_total_l Z tower.graph gen z
        have lt := i.mem.mpr ((ft_image_member_l Z tower.graph gen points hr hq).mpr hz)
        rcases (ih z hz (oa.mem hz) r hr).2 with eq|lt'
        · exact eq.symm ▸ lt
        · exact oq.transitive _ lt _ lt'
      refine ⟨sub,?_⟩
      rcases KP.ordinal_trichotomy_l kd oa' oq with eq|lt|gt
      · exact .inl eq
      · exact .inr lt
      · exact (KP.mem_irrefl_d kd _ (sub _ gt)).elim
  obtain ⟨le,lt⟩ := bound x ox p im
  constructor
  · rcases lt with eq | lt
    · exact ⟨p,eq ▸ ev x⟩
    · obtain ⟨l,_,eq⟩ := (i.full _ _).mp lt
      exact ⟨l,eq.symm ▸ ev x⟩
  · intro l gl
    apply (image_subset_iff_l i.map i.inj i.full).mp
    rw [Gval_d.unique_l tower.order Z gen gl (ev x)]
    exact le

variable (enum : Nat → M.Domain) (onto : Function.Surjective enum)
    (high : UnboundedInaccessibles CM) (sc : SupercompactAt I δ)

include tower gen wf onto high sc

theorem actual_delta (full : k = .full) (i : FullMap N D)
    {φ : Matrix} {l p : N.Domain} (val : Gval_d M P R P G δ (i.map l))
    (box : MatrixDirectedBox CN φ l p) : Maximality.Sat D φ (i.map p) := by
  obtain ⟨d,im⟩ := ft_image_total_l Z tower.graph gen δ
  have cmp := ordinal_comparison CM tower gen wf i (v_ordinal_l I tower.rank) im
  exact full_map_delta CM tower gen wf enum onto high sc full i im (cmp.2 l val) box

end UltimateL.Seed
