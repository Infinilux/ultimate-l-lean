import UltimateL_WoodinGHShortCutFamily
import UltimateL_WoodinGHOriginalRootFromSeedPoint
import YesMetaZFC.SetTheory.InnerModel.RankClass

/-! Reflection from the actual union of full-real relative models. For one
existential over a bounded matrix, the only positive witness belongs to
some stage by the definition of union. No collection/choice of witnesses
over all reals, union model of ZF, or elementary-chain assumption. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

def ghSeedUnion {ι : Type} (i₀ : ι) {R : M.Domain} {B S : ι → M.Domain}
    (t : ∀ i, Seed (M:=M) (B i) R (S i)) : Structure :=
  rc_model_l Z (fun a => ∃ i : ι, La_d (S i) a)
    (fun _a oa => ⟨i₀,la_ordinal_l (S i₀) (ZF.models_kpi_l Z) (t i₀).transitive oa⟩)

def ghSeedUnionIncl {ι : Type} (i₀ : ι) {R : M.Domain} {B S : ι → M.Domain}
    (t : ∀ i, Seed (M:=M) (B i) R (S i)) (i : ι) :
    FullMap (relativeModel Z (S i)) (ghSeedUnion Z i₀ t) where
  map y := ⟨y.val,i,y.property⟩
  inj := fun _a _b h => Subtype.ext (congrArg (fun z : (ghSeedUnion Z i₀ t).Domain => z.val) h)
  full := fun a y => ⟨fun ya => ⟨⟨y.val,la_transitive_l (S i) (ZF.models_kpi_l Z)
    (t i).transitive a.property ya⟩,ya,Subtype.ext rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩

private theorem unionExists {N H : Structure.{0}} (W : N.Models ZF) (e : FullMap N H)
    (a q v : N.Domain) (oq : N.IsOrdinal q) (ψ : Formula 1 3) (d : ψ.IsDelta0)
    (cl : (show Formula 1 2 from .existsE ψ).FreeClosed)
    (root : ∀ y : H.Domain,
      Formula.satisfies (⟨Fin.cases y (fun _ => e.map q),fun _ => e.map q⟩ : Env H 2) (.existsE ψ) ↔
        y=e.map a)
    (hit : Formula.satisfies ((⟨Fin.cases (e.map a) (fun _ => e.map q),fun _ => e.map q⟩ : Env H 2).push (e.map v)) ψ) :
    Formula.satisfies (⟨fun _ => a,fun _ => a⟩ : Env N 1) (gh_raw_od_m (.existsE ψ)) := by
  let σ : Env N 1 := ⟨fun _ => q,fun _ => q⟩
  have ord : Formula.satisfies σ (KP.ord0_m .newest) := (KP.ord0_sat_l (ZF.modelsKP W) σ .newest).mpr oq
  refine (gh_raw_od_model_truth N a (.existsE ψ) cl).mpr ⟨q,ord,?_⟩
  intro y
  let ρ : Env N 2 := ⟨Fin.cases y (fun _ => q),fun _ => q⟩
  let η : Env H 2 := ⟨Fin.cases (e.map y) (fun _ => e.map q),fun _ => e.map q⟩
  have bounded (b : N.Domain) :
      Formula.satisfies (ρ.push b) ψ ↔ Formula.satisfies (η.push (e.map b)) ψ := by
    have im := delta0_image_l e.map e.inj e.full d (ρ.push b)
    rw [image_env_push_l] at im
    have eq : image_env_l e.map ρ = η := by
      unfold image_env_l η
      rw [Env.mk.injEq]
      exact ⟨funext (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0))),rfl⟩
    simpa only [eq] using im
  change Formula.satisfies ρ (.existsE ψ) ↔ N.SameMembers y a
  constructor
  · intro h
    obtain ⟨b,hb⟩ := (Formula.satisfies_exists_iff ..).mp h
    have eq := e.inj ((root (e.map y)).mp ((Formula.satisfies_exists_iff ..).mpr ⟨_,(bounded b).mp hb⟩))
    exact eq ▸ fun _ => Iff.rfl
  · intro h
    have eq := W.1.eq_of_same_members y a h
    obtain rfl := eq
    exact (Formula.satisfies_exists_iff ..).mpr ⟨v,(bounded v).mpr hit⟩

set_option maxHeartbeats 1300000 in
theorem gh_exists_bounded_original_root_from_seed_union {ι : Type} (i₀ : ι) {w R θ x q f g : M.Domain}
    {B S : ι → M.Domain} (t : ∀ i, Seed (M:=M) (B i) R (S i))
    (br : ∀ i, M.MemberSubset (B i) R) (real : Baire_d J w R) (dc : Dc_d J w) (th : Theta J R θ)
    (xr : M.mem x R) (oq : M.IsOrdinal q) (idx : Kc_index_d J w f g)
    (ψ : Formula 1 3) (d : ψ.IsDelta0) (cl : (show Formula 1 2 from .existsE ψ).FreeClosed)
    (root : ∀ y : (ghSeedUnion Z i₀ t).Domain,
      let p : (ghSeedUnion Z i₀ t).Domain := ⟨q,i₀,la_ordinal_l _ (ZF.models_kpi_l Z) (t i₀).transitive oq⟩
      Formula.satisfies (⟨Fin.cases y (fun _ => p),fun _ => p⟩ : Env (ghSeedUnion Z i₀ t) 2) (.existsE ψ) ↔ y.val=x) :
    ∃ i, GhNamedOriginalRoot Z R θ (S i) x (.existsE ψ) := by
  let H := ghSeedUnion Z i₀ t
  have named i : La_d (S i) x := la_transitive_l _ (ZF.models_kpi_l Z) (t i).transitive ((t i).real Z).property xr
  let a : H.Domain := ⟨x,i₀,named i₀⟩
  let p : H.Domain := ⟨q,i₀,la_ordinal_l _ (ZF.models_kpi_l Z) (t i₀).transitive oq⟩
  let ρ : Env H 2 := ⟨Fin.cases a (fun _ => p),fun _ => p⟩
  obtain ⟨v,hv⟩ := (Formula.satisfies_exists_iff ρ ψ).mp ((root a).mpr rfl)
  obtain ⟨i,vi⟩ := v.property
  let L := relativeModel Z (S i)
  let W := la_model_zf_l (S i) Z (t i).transitive
  let e := ghSeedUnionIncl Z i₀ t i
  let x' : L.Domain := ⟨x,named i⟩
  let q' : L.Domain := ⟨q,la_ordinal_l _ (ZF.models_kpi_l Z) (t i).transitive oq⟩
  let v' : L.Domain := ⟨v.val,vi⟩
  let ein : FullMap L M := ⟨Subtype.val,(la_inner_l Z (t i).transitive).inj,(la_inner_l Z (t i).transitive).full⟩
  have oi : L.IsOrdinal q' := (KP.kp_ord_image_l (ZF.modelsKP W) K ein.map ein.inj ein.full).mpr oq
  refine ⟨i,gh_named_original_root_of_seed_point Z real dc th (br i) (t i) xr idx (.existsE ψ) cl
    ⟨x',rfl,unionExists W e x' q' v' oi ψ d cl ?_ hv⟩⟩
  intro y
  exact (root y).trans ⟨fun eq => Subtype.ext eq,fun h => congrArg Subtype.val h⟩

#print axioms gh_exists_bounded_original_root_from_seed_union
end UltimateL.Intro.RankMarker
