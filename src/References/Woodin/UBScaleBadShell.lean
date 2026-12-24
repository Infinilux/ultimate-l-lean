import UBScaleSmallShell
import YesMetaZFC.SetTheory.Stationary.SingleTowerSeedCollapse
import YesMetaZFC.Model.Forcing.Extension.Generic

/-! Query-independent tower seed bad-shell reflection, generalized from
ct_bad_shell_seed_l. This handles any fixed actual closed first-order
predicate, without invoking sharp-specific comparison or external hull
well-foundedness. It isolates the precise target-seed contradiction
needed to finish the club argument. -/
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {w δ V P R X A : M.Domain} {J : M.Domain → Prop}
    (hw : M.IsOmega w) (woodin : Woodin_d I δ) (rank : V_d I δ V)
    (carrier : Ct_carrier_d I w V P)
    (order : ∀ a b, Entry_d M a b R ↔ M.mem a P ∧ M.mem b P ∧ Ft_le_d (M:=M) a b)
    (gen : Generic_d M P R P J)
local_alias "N" => ft_structure_l Z order gen
local_alias "ZN" => ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "O" => ct_order_l Z carrier order
local_alias "E" => extension_l M Z P R P J
local_alias "ZE" => preserves_zf_l O Z gen

variable (e : CheckedMap M E) (ground : ∀ a, Gval_d M P R P J a (e.map a))
    (π : CheckedMap N E) (copies : ∀ p, Ct_copy_d C order gen e.map p (π.map p))
    (h : M.Domain → N.Domain) (images : ∀ a, Ft_image_d Z order gen a (h a))

include C hw woodin rank carrier order gen e ground π copies h images in
theorem arbitrary_bad_shell_seed {n : Nat} (φ : Formula 1 (n+1)) (closed : φ.FreeClosed)
    (ρ : Env M n) (i : Fin n) (eqA : ρ.bound i=A)
    (xV : M.mem X V) (tr : M.TransitiveSet X) (un : M.IsUnionOf X A)
    (ga : J A) (bad : ∀ x, M.mem x A → Formula.satisfies (ρ.push x) φ) :
    ∃ s B F u : N.Domain, N.TransitiveSet B ∧ Mc_iso_d s B F ∧ π.map B=e.map X ∧
      Ft_image_d Z order gen w u ∧ N.CardinalLessOrEqual IN B u ∧
      (∀ x, M.mem x X → ∃ r, Ft_copy_d C order gen F x r ∧ π.map r=e.map x) ∧
      Formula.satisfies ((image_env_l h ρ).push s) φ := by
  obtain ⟨s,B,F,u,bt,iso,eq,wi,small,fixed,select⟩ :=
    ct_seed_collapse_l C hw woodin rank carrier order gen e.map e.inj e.full ground
      π.map π.inj π.full copies xV tr
  have sA := (select A (gen.proper A ga).1 un (h A) (images A)).mpr ga
  let all : Formula 1 n := Formula.forallMem (.bound i) φ
  have closeAll : all.FreeClosed := ⟨⟨rfl,rfl⟩,closed⟩
  have source : Formula.satisfies ρ all := (Formula.satisfies_forallMem_iff ρ _ _).mpr
    (fun x hx => bad x (eqA ▸ hx))
  have target := (ft_project_elementary_l C hw rank (Ct_carrier_d.refines_l I carrier) order gen
    all closeAll ρ (image_env_l h ρ) (fun j => images (ρ.bound j))).mpr source
  have sat := (Formula.satisfies_forallMem_iff (image_env_l h ρ) _ _).mp target s
    (show N.mem s (h (ρ.bound i)) from (congrArg h eqA).symm ▸ sA)
  exact ⟨s,B,F,u,bt,iso,eq,wi,small,fixed,sat⟩

/- If no actual accepted generic seed can satisfy the reflected bad
formula, stationarity is impossible. This uses actual tower forcing and
internal countability of test points, not host-list enumerations of
model omega. Host countability is used ONLY for existence of a generic. -/
include C hw woodin rank carrier order in
theorem arbitrary_bad_shell_nonstationary {n : Nat}
    (host : Nat → M.Domain) (onto : Function.Surjective host)
    (φ : Formula 1 (n+1)) (closed : φ.FreeClosed)
    (ρ : Env M n) (i : Fin n) (eqA : ρ.bound i=A)
    (xV : M.mem X V) (tr : M.TransitiveSet X)
    (aV : M.mem A V) (bad : ∀ x, M.mem x A → Formula.satisfies (ρ.push x) φ)
    (noSeed :
      ∀ {G : M.Domain → Prop} (g : Generic_d M P R P G),
        let N' := ft_structure_l Z order g
        let E' := extension_l M Z P R P G
        let ZN' := ZFC.models_zf_l (ft_models_zfc_l C hw rank (Ct_carrier_d.refines_l I carrier) order g)
        ∀ (e' : CheckedMap M E') (π' : CheckedMap N' E') (h' : M.Domain → N'.Domain),
        (∀ a, Gval_d M P R P G a (e'.map a)) →
        (∀ p, Ct_copy_d C order g e'.map p (π'.map p)) →
        (∀ a, Ft_image_d Z order g a (h' a)) →
        G A →
        ∀ s B F u : N'.Domain, N'.TransitiveSet B → Mc_iso_d s B F → π'.map B=e'.map X →
          Ft_image_d Z order g w u → N'.CardinalLessOrEqual (kp_pair_l (ZF.modelsKP ZN')) B u →
          (∀ x, M.mem x X → ∃ r, Ft_copy_d C order g F x r ∧ π'.map r=e'.map x) →
          ¬ Formula.satisfies ((image_env_l h' ρ).push s) φ) :
    ∀ T, ¬ Cs_stationary_d I w X T A := by
  intro T stat
  have un := stat.1.union_l I Z hw
  have aP := (carrier A).mpr ⟨⟨aV,X,T,un,stat.1⟩,stat.2⟩
  obtain ⟨G,g,ga⟩ := internal_generic_l O host onto aP
    (fun eq => KP.mem_irrefl_d (ZF.modelsKP Z) P (eq ▸ aP))
  obtain ⟨e,cks,ef,ei⟩ := check_map_l O Z g ga
  have ground a := (gval_check_map_l O Z g ga e cks a (e a)).mpr rfl
  let eg : CheckedMap M (extension_l M Z P R P G) := ⟨e,ei,ef⟩
  obtain ⟨π,pi,pf,copies,_,_⟩ := ct_reals_l C hw woodin rank carrier order g e ei ef ground
  let pg : CheckedMap (ft_structure_l Z order g) (extension_l M Z P R P G) := ⟨π,pi,pf⟩
  let h a := Classical.choose (ft_image_total_l Z order g a)
  have images a := Classical.choose_spec (ft_image_total_l Z order g a)
  obtain ⟨s,B,F,u,bt,iso,eq,wi,small,fixed,sat⟩ :=
    arbitrary_bad_shell_seed C hw woodin rank carrier order g eg ground pg copies h images φ closed ρ i eqA xV tr un ga bad
  exact noSeed g eg pg h ground copies images ga s B F u bt iso eq wi small fixed sat

#print axioms arbitrary_bad_shell_seed
#print axioms arbitrary_bad_shell_nonstationary
end UltimateL.HODSeat.UBScaleSource

