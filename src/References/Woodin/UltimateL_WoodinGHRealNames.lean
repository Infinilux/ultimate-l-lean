import UltimateL_WoodinGHDigitRange

/-! A variable denotes a set through an OD graph on the reals.
Stability is tested separately at each possible member. -/


namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R C : M.Domain} (real : Baire_d J w R)

def GhReading (w : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  ∃ G, Od_d G ∧ ∀ x, Fn0_d w w x → ∀ a, Rd_entry_d x a G ↔ a = f x

def GhStable (w : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  ∀ x, Fn0_d w w x → ∀ a, ∃ n, M.mem n w ∧ ∀ y, Fn0_d w w y →
    GhNear (M := M) n x y → (M.mem a (f x) ↔ M.mem a (f y))

def GhName (w C : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  GhReading (M := M) w f ∧ GhStable (M := M) w f ∧
    ∀ x, Fn0_d w w x → M.MemberSubset (f x) C

def GhRealName (w : M.Domain) (f : M.Domain → M.Domain) : Prop :=
  GhReading (M := M) w f ∧ GhStable (M := M) w f ∧ ∀ x, Fn0_d w w x → Fn0_d w w (f x)

theorem gh_name_real {f : M.Domain → M.Domain} (range : GhDigitRange (M := M) w C)
    (a : GhRealName (M := M) w f) : GhName (M := M) w C f :=
  ⟨a.1,a.2.1,fun x xf => range.2 _ (a.2.2 x xf)⟩

include real in
theorem gh_reading_make {n} (φ : BinarySchema n) (ρ : Env M n) (od : ∀ i, Od_d (ρ.bound i))
    {S : M.Domain → M.Domain → Prop} (sat : ∀ x a, φ.denote ρ x a ↔ S x a)
    (total : ∀ x, Fn0_d w w x → ∃ a, S x a ∧ ∀ b, S x b → a = b) :
    ∃ f, GhReading (M := M) w f ∧ ∀ x, Fn0_d w w x → S x (f x) := by
  have ex (x) : ∃ a, Fn0_d w w x → S x a := by
    by_cases xf : Fn0_d w w x
    · obtain ⟨a,h,_⟩ := total x xf
      exact ⟨a,fun _ => h⟩
    exact ⟨x,fun h => (xf h).elim⟩
  let f x := Classical.choose (ex x)
  have law x := Classical.choose_spec (ex x)
  have uniq x (xf : Fn0_d w w x) a b (h : S x a) (k : S x b) : a = b := by
    obtain ⟨_,_,u⟩ := total x xf
    exact (u a h).symm.trans (u b k)
  obtain ⟨_,G,_,og,rd⟩ := gh_table Z φ real.1 ρ S sat (gh_baire_od Z real) od
    (fun x xr => (total x (fn0_of_function_l K ((real.2 x).mp xr))).imp fun _ h => h.1)
    (fun x xr => uniq x (fn0_of_function_l K ((real.2 x).mp xr)))
  refine ⟨f,⟨G,og,?_⟩,law⟩
  intro x xf a
  exact (rd x a).trans ⟨fun h => uniq x xf a _ h.2 (law x xf),
    fun eq => ⟨(real.2 x).mpr (fn0_function_l K xf),eq.symm ▸ law x xf⟩⟩

include Z in
theorem gh_stable_id (hw : M.IsOmega w) : GhStable (M := M) w id := by
  intro x xf a
  by_cases hit : ∃ i v, M.mem i w ∧ KPair_d M a i v
  · obtain ⟨i,v,iw,p⟩ := hit
    obtain ⟨n,s,nw⟩ := hw.1.2 i iw
    have mem (z) : M.mem a z ↔ Rd_entry_d i v z :=
      ⟨fun h => ⟨a,p,h⟩,fun ⟨b,q,h⟩ => kpair_unique_l M Z.1 q p ▸ h⟩
    exact ⟨n,nw,fun y _ near => (mem x).trans ((near i s.predecessor_mem v).trans (mem y).symm)⟩
  obtain ⟨o,_,ow⟩ := hw.1.1
  have miss {z} (zf : Fn0_d w w z) (h : M.mem a z) : False := by
    obtain ⟨i,iw,v,_,p⟩ := zf.1 a h
    exact hit ⟨i,v,iw,p⟩
  exact ⟨o,ow,fun _ yf _ => iff_of_false (miss xf) (miss yf)⟩

include real in
theorem gh_real_id : GhRealName (M := M) w id := by
  obtain ⟨_,G,_,og,rd⟩ := gh_od_identity Z real.1 (gh_baire_od Z real)
  refine ⟨⟨G,og,?_⟩,gh_stable_id Z real.1,fun _ h => h⟩
  intro x xf a
  exact (rd x a).trans ⟨fun h => h.2.symm,fun eq =>
    ⟨(real.2 x).mpr (fn0_function_l K xf),eq.symm⟩⟩

include real in
theorem gh_real_constant {a : M.Domain} (oa : Od_d a) (af : Fn0_d w w a) :
    GhRealName (M := M) w (fun _ => a) := by
  let φ : BinarySchema 1 := ⟨closedₛ ghEqual_m .newest (.bound 2)⟩
  let ρ : Env M 1 := ⟨fun _ => a,fun _ => a⟩
  obtain ⟨_,G,_,og,rd⟩ := gh_table Z φ real.1 ρ (fun _ y => y = a) (by
    intro x y
    simp only [φ,schema_eval,ghEqual_sat_l Z.1]
    rfl) (gh_baire_od Z real) (fun _ => oa) (fun _ _ => ⟨a,rfl⟩)
      (fun _ _ _ _ h k => h.trans k.symm)
  obtain ⟨o,_,ow⟩ := real.1.1.1
  refine ⟨⟨G,og,?_⟩,fun _ _ _ => ⟨o,ow,fun _ _ _ => Iff.rfl⟩,fun _ _ => af⟩
  intro x xf b
  exact (rd x b).trans ⟨And.right,fun eq => ⟨(real.2 x).mpr (fn0_function_l K xf),eq⟩⟩

#print axioms gh_name_real
#print axioms gh_reading_make
#print axioms gh_stable_id
#print axioms gh_real_id
#print axioms gh_real_constant
end UltimateL.Intro.RankMarker
