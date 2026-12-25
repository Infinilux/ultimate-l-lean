import UltimateL_Intro_NestedJensen
import UltimateL_PrelimRealization
import YesMetaZFC.Model.Forcing.Ground.Ordinals

/-! Absolute truth for the *actual* ∞-Borel formula on exactly P and
the packed input u, even for a generic extension of a relative HOD
inside a larger ill-founded ZF model. The relative Jensen copy proof
is adapted from GHRelativePacketRead; this file imports no scale or
reflection theorem. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive
open UltimateL.Sealing UltimateL.Intro
set_option maxHeartbeats 2400000
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z

def GhCjRelativeTruth (φ : Formula 1 2) (P u : M.Domain) : Prop :=
  ∃ T, ∃ s : Seed (M:=M) P u T,
    let V := relativeModel Z T
    let p : V.Domain := ⟨P,s.contains_left Z⟩
    let r : V.Domain := ⟨u,s.contains_right Z⟩
    Formula.satisfies (⟨Fin.cases p (fun _ => r),fun _ => p⟩ : Env V 2) φ

private theorem cj_common_seed_truth {N : Structure.{0}} (W : N.Models ZF) (e : FullMap N M)
    (ontoOrd : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {S : N.Domain}
    {n : Nat} (φ : Formula 1 n) (ρ : Env (relativeModel W S) n) :
    ∃ j : (relativeModel W S).Domain → (relativeModel Z (e.map S)).Domain,
      (∀ q, (j q).val = e.map q.val) ∧
      (Formula.satisfies ρ φ ↔ Formula.satisfies (image_env_l j ρ) φ) := by
  let H := relativeModel W S
  let L := relativeModel Z (e.map S)
  have up (a : H.Domain) : La_d (e.map S) (e.map a.val) := by
    obtain ⟨β,Y,⟨bo,by'⟩,ay⟩ := a.property
    exact ⟨e.map β,e.map Y,⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mp bo,
      ja_value_image_l e.map e.inj e.full by'⟩,e.mem.mpr ay⟩
  let j : H.Domain → L.Domain := fun a => ⟨e.map a.val,up a⟩
  have onto : Function.Surjective j := by
    intro y
    obtain ⟨β,V,⟨bo,bv⟩,yv⟩ := y.property
    obtain ⟨b,rfl⟩ := ontoOrd β bo
    have bb := (KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr bo
    obtain ⟨U,bu⟩ := ja_value_exists_l S (ZF.models_kpi_l W) b
    have eq := ja_value_unique_l (e.map S) (ZF.models_kpi_l Z)
      (ja_value_image_l e.map e.inj e.full bu) bv
    obtain ⟨x,xu,ex⟩ := (e.full U y.val).mp (eq.symm ▸ yv)
    exact ⟨⟨x,b,U,⟨bb,bu⟩,xu⟩,Subtype.ext ex⟩
  exact ⟨j,fun _ => rfl,formula_image_l j onto (fun x y => e.mem.symm) φ ρ⟩


include Z
/-- Full maps need only cover ambient ordinals; all real parameters
of the specific read are mapped literally. No global theory transfer. -/
theorem gh_cj_same_packet_truth {L : Structure.{0}} (W : L.Models ZF) (e : FullMap L M)
    (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    (φ : Formula 1 2) (P u : L.Domain) :
    GhCjRelativeTruth W φ P u ↔ GhCjRelativeTruth Z φ (e.map P) (e.map u) := by
  obtain ⟨T,s⟩ := seed_exists W P u
  let A := relativeModel W T
  let B := relativeModel Z (e.map T)
  have moved := s.image Z W ⟨e.inj,e.full,ord⟩
  let p : A.Domain := ⟨P,s.contains_left W⟩
  let r : A.Domain := ⟨u,s.contains_right W⟩
  let p' : B.Domain := ⟨e.map P,moved.contains_left Z⟩
  let r' : B.Domain := ⟨e.map u,moved.contains_right Z⟩
  let v : Env A 2 := ⟨Fin.cases p (fun _ => r),fun _ => p⟩
  let w : Env B 2 := ⟨Fin.cases p' (fun _ => r'),fun _ => p'⟩
  obtain ⟨j,map,truth⟩ := cj_common_seed_truth Z W e ord φ v
  have eq : image_env_l j v = w := by
    rw [image_env_l,Env.mk.injEq]
    exact ⟨funext (Fin.cases (Subtype.ext (map p)) (fun i => by have h : i = 0 := Fin.ext (by omega); subst i; exact Subtype.ext (map r))),funext (fun _ => Subtype.ext (map p))⟩
  rw [eq] at truth
  constructor
  · rintro ⟨U,ss,h⟩
    have hU : U=T := ss.unique W s
    subst U
    exact ⟨e.map T,moved,truth.mp h⟩
  · rintro ⟨U,ss,h⟩
    have hU : U=e.map T := ss.unique Z moved
    subst U
    exact ⟨T,s,truth.mpr h⟩

/-- For an actual filter H in the outer universe and a generic for a
ground full-height class, realize the genuine forcing extension by its
actual name values. The two-real packet query is then absolute for
*all extension parameters*, including newly generic reals. -/
theorem gh_cj_generic_extension_read {L : Structure.{0}} (W : L.Models ZF)
    (e : FullMap L M) (ord : ∀ a, M.IsOrdinal a → ∃ b, e.map b=a)
    {I S z : L.Domain} {G : L.Domain → Prop} (O : Cond_order_d L I S z)
    (gen : Generic_d L I S z G) {H : M.Domain}
    (Hactual : ∀ y, M.mem y H ↔ ∃ a, G a ∧ e.map a=y) :
    let E := extension_l L W I S z G
    let W' := preserves_zf_l O W gen
    ∃ j : FullMap E M, (∀ a b, Gval_d L I S z G a b → j.map b=e.map a) ∧
      (∀ a, M.IsOrdinal a → ∃ c, j.map c=a) ∧
      ∀ (φ : Formula 1 2) (P u : E.Domain),
        GhCjRelativeTruth W' φ P u ↔ GhCjRelativeTruth Z φ (j.map P) (j.map u) := by
  let E := extension_l L W I S z G
  let W' := preserves_zf_l O W gen
  obtain ⟨j,inj,full,old,_⟩ := UltimateL.Prelim.internal_realize W Z O gen e.map e.inj e.full Hactual
  let j' : FullMap E M := ⟨j,inj,full⟩
  obtain ⟨b,hb⟩ := gen.inhabited
  obtain ⟨k,chk,_,_⟩ := check_map_l O W gen hb
  have jo (a) (oa : M.IsOrdinal a) : ∃ c, j'.map c=a := by
    obtain ⟨a₀,eq⟩ := ord a oa
    exact ⟨k a₀,(old a₀ _ ((gval_check_map_l O W gen hb k chk a₀ _).mpr rfl)).trans eq⟩
  exact ⟨j',old,jo,fun φ P u => gh_cj_same_packet_truth Z W' j' jo φ P u⟩

#print axioms gh_cj_same_packet_truth
#print axioms gh_cj_generic_extension_read
end UltimateL.Intro.RankMarker



