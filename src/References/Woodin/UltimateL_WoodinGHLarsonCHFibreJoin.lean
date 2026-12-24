import UltimateL_WoodinGHLarsonCHSandwich
import UltimateL_WoodinGHLarsonRealJoin
import UltimateL_WoodinGHLarsonOldPairCode

/-! Join the same two realized generics: the coding real, without any
new indexing parameter, recovers the whole first-stage union. The
joined real generates exactly the class of the second extension,
hence its CH occurs at a constructibility degree above the old real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF) {S y A₀ : M.Domain}

def gh_larson_relative_inclusion (s : Seed (M:=M) S y A₀) :
    FullMap (relativeModel Z A₀) M :=
  ⟨Subtype.val,(la_inner_l Z s.transitive).inj,(la_inner_l Z s.transitive).full⟩

variable (s : Seed (M:=M) S y A₀)
local_alias "N" => relativeModel Z A₀
local_alias "e" => gh_larson_relative_inclusion Z s
variable (C : (N).Models ZFC)
local_alias "W" => ZFC.models_zf_l C
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "Iₘ" => kp_pair_l (ZF.modelsKP Z)
variable {w Ω A B L D T tag : (N).Domain} {H F W₀ : M.Domain}
variable (data : GhLarsonClosedCH C w A Ω B L)
variable (g : Generic_d N B L B (fun p => M.mem (e.map p) H))
local_alias "E" => extension_l N W B L B (fun p => M.mem (e.map p) H)
local_alias "V" => preserves_zf_l data.order W g
variable (J : FullMap E M)
variable {P Q V₂ Y₂ T₂ : (E).Domain} {H₂ : M.Domain}
variable (O₂ : Cond_order_d E P Q P)
variable (g₂ : Generic_d E P Q P (fun p => M.mem (J.map p) H₂))
local_alias "E₂" => extension_l E V P Q P (fun p => M.mem (J.map p) H₂)
local_alias "V₂f" => preserves_zf_l O₂ V g₂
variable (J₂ : FullMap E₂ M)

set_option maxHeartbeats 1000000 in
theorem gh_larson_cofinal_ch_of_two_actual_extensions
    (hw : M.IsOmega (e.map w)) (yf : Fn0_d (e.map w) (e.map w) y)
    (small : M.MemberSubset H (e.map B))
    (ground : ∀ a, ∃ x, J.map x = e.map a)
    (val : ∀ τ x, Qval_d N B L B (fun p => M.mem (e.map p) H) τ x →
      GhLarsonFibreValue e B τ H (J.map x))
    (fn : M.IsSetFunctionFromTo Iₘ F (e.map Ω) (e.map A))
    (edges : ∀ x a, Entry_d M x a F ↔ ∃ p, M.mem (e.map p) H ∧
      ∃ i t, Entry_d N i t p ∧ e.map i = x ∧ e.map t = a)
    (tt : (N).IsSetInjectionFromTo I tag Ω A)
    (typed : M.IsSetRelationOn Iₘ W₀ (e.map A))
    (recover : ∀ i b, Rd_entry_d i b F ↔ ∃ a,
      Rd_entry_d i a (e.map tag) ∧ Rd_entry_d a b W₀)
    (small₂ : M.MemberSubset H₂ (J.map P))
    (fixed₂ : ∀ a x, Gval_d E P Q P (fun p => M.mem (J.map p) H₂) a x → J₂.map x = J.map a)
    (val₂ : ∀ τ x, Qval_d E P Q P (fun p => M.mem (J.map p) H₂) τ x →
      GhLarsonFibreValue J P τ H₂ (J₂.map x))
    {x : (E₂).Domain}
    (xs : M.MemberSubset (J₂.map x) (e.map w))
    (hits : ∀ a b, M.mem a (e.map A) → M.mem b (e.map A) →
      (Rd_entry_d a b W₀ ↔ gh_pair_col_hit_d (e.map w) (e.map D) (e.map A)
        (e.map T) (J₂.map x) a b))
    (read₂ : ∀ p, (E).mem p P → (M.mem (J.map p) H₂ ↔
      GhLarsonADRecovered (J.map V₂) (J.map Y₂) (J.map T₂) (J₂.map x) (J.map p)))
    (ch₂ : CH_d (kp_pair_l (ZF.modelsKP V₂f))) :
    ∃ z A, Fn0_d (e.map w) (e.map w) z ∧ GhSIn S z y ∧
      ∃ q : Seed (M:=M) S z A, CH_d (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z q.transitive))) := by
  have ground₂ a := gh_larson_realized_extension_contains_ground V J O₂ g₂ J₂ fixed₂ a
  have ord₁ a (ao : M.IsOrdinal a) : ∃ b, J.map b = a :=
    ground ⟨a,la_ordinal_l A₀ (ZF.models_kpi_l Z) s.transitive ao⟩
  have ord₂ a (ao : M.IsOrdinal a) : ∃ b, J₂.map b = a := by
    obtain ⟨b,rfl⟩ := ord₁ a ao
    exact ground₂ b
  have both a : ∃ b, J₂.map b = e.map a := by
    obtain ⟨a₁,h₁⟩ := ground a
    obtain ⟨a₂,h₂⟩ := ground₂ a₁
    exact ⟨a₂,h₂.trans h₁⟩
  obtain ⟨S₀,y₀⟩ := gh_s_seed_names Z s
  have hasS : ∃ a, J₂.map a = S := both (⟨S,S₀⟩ : (N).Domain)
  obtain ⟨y₂,eqy⟩ := both (⟨y,y₀⟩ : (N).Domain)
  change J₂.map y₂ = y at eqy
  have yf₂ : Fn0_d (e.map w) (e.map w) (J₂.map y₂) := eqy.symm ▸ yf
  obtain ⟨z,zf,foundY,foundX⟩ := gh_larson_join_real_in_full_class Z V₂f J₂ ord₂ hasS hw yf₂ xs
  let z' := J₂.map z
  have foundY' : GhSIn S z' y := eqy ▸ foundY
  obtain ⟨A₁,s₁⟩ := seed_exists Z S z'
  let U := relativeModel Z A₁
  let ZU := la_model_zf_l A₁ Z s₁.transitive
  let j := gh_larson_relative_inclusion Z s₁
  let x₁ : U.Domain := ⟨J₂.map x,(gh_s_in_iff Z s₁).mp foundX⟩
  have uOrd a (ao : M.IsOrdinal a) : ∃ b, j.map b = a :=
    ⟨⟨a,la_ordinal_l A₁ (ZF.models_kpi_l Z) s₁.transitive ao⟩,rfl⟩
  obtain ⟨k,comm⟩ := gh_larson_constructible_seed_into_class Z ZU j uOrd s
    ⟨⟨S,(gh_s_seed_names Z s₁).1⟩,rfl⟩
    ⟨⟨y,(gh_s_in_iff Z s₁).mp foundY'⟩,rfl⟩
  have typed' : M.IsSetRelationOn Iₘ W₀ (j.map (k.map A)) := (comm A).symm ▸ typed
  have hx₁ : j.map x₁ = J₂.map x := rfl
  have hits' a b : M.mem a (j.map (k.map A)) → M.mem b (j.map (k.map A)) →
      (Rd_entry_d a b W₀ ↔ gh_pair_col_hit_d (j.map (k.map w)) (j.map (k.map D)) (j.map (k.map A))
        (j.map (k.map T)) (j.map x₁) a b) := by
    simpa only [comm,hx₁,gh_larson_relative_inclusion] using hits a b
  obtain ⟨W₁,eqW,_⟩ := gh_larson_decode_old_pairs ZU Z j typed' hits'
  have tt' := image_injection_l (hEN:=ZU.1) (hPN:=KP.exists_pair (ZF.modelsKP ZU))
    k.map k.inj k.full tt
  have fn' : M.IsSetFunctionFromTo Iₘ F (j.map (k.map Ω)) (j.map (k.map A)) := by
    simpa only [comm,gh_larson_relative_inclusion] using fn
  have recover' i b : Rd_entry_d i b F ↔ ∃ a,
      Rd_entry_d i a (j.map (k.map tag)) ∧ Rd_entry_d a b W₀ := by
    simpa only [comm,gh_larson_relative_inclusion] using recover i b
  obtain ⟨F₁,eqF,_,_⟩ := gh_larson_read_entire_function ZU Z j tt' fn' recover' eqW
  obtain ⟨k₁,comm₁⟩ := gh_larson_first_extension_in_submodel C Z ZU e j k comm data small g
    (eqF.symm ▸ fn) (eqF.symm ▸ edges) J val
  exact ⟨z',A₁,zf,foundY',s₁,
    gh_larson_ch_in_join_model Z V J ord₁ O₂ small₂ g₂ s₁ k₁ comm₁ foundX read₂
      J₂ fixed₂ val₂ hasS ⟨z,rfl⟩ ch₂⟩

#print axioms gh_larson_cofinal_ch_of_two_actual_extensions
end UltimateL.Intro.RankMarker
