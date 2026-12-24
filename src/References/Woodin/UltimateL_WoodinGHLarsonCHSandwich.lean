import UltimateL_WoodinGHLarsonFirstExtensionFactor
import UltimateL_WoodinGHLarsonAlmostDisjointRecover
import UltimateL_WoodinGHLarsonCCCPreservesCH

/-! Actual two-way factorization of the second extension, not a
downward absoluteness assertion for CH. The coding real gives the
entire second filter, and the whole relative model is included by
ordinal fullness and the two original seed parameters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
variable {N M P : Structure.{0}}

/-- Exact bidirectional identification preserves CH including
the actual powerset and the actual first Hartogs ordinal. -/
theorem gh_larson_ch_of_dual_factors
    (W : N.Models ZF) (V : P.Models ZF)
    (i : FullMap N M) (j : FullMap P M)
    (f : FullMap N P) (k : FullMap P N)
    (fi : ∀ x, j.map (f.map x) = i.map x)
    (kj : ∀ y, i.map (k.map y) = j.map y)
    (h : CH_d (kp_pair_l (ZF.modelsKP W))) :
    CH_d (kp_pair_l (ZF.modelsKP V)) := by
  have kf x : k.map (f.map x) = x := i.inj ((kj (f.map x)).trans (fi x))
  have fk y : f.map (k.map y) = y := j.inj ((fi (k.map y)).trans (kj y))
  let K := ZF.modelsKP W
  let L := ZF.modelsKP V
  have forward {x y t} (h : N.IsSetInjectionFromTo (kp_pair_l K) t x y) :
      P.IsSetInjectionFromTo (kp_pair_l L) (f.map t) (f.map x) (f.map y) :=
    image_injection_l (hEN:=V.1) (hPN:=KP.exists_pair L) f.map f.inj f.full h
  have backward {x y t} (h : P.IsSetInjectionFromTo (kp_pair_l L) t x y) :
      N.IsSetInjectionFromTo (kp_pair_l K) (k.map t) (k.map x) (k.map y) :=
    image_injection_l (hEN:=W.1) (hPN:=KP.exists_pair K) k.map k.inj k.full h
  obtain ⟨w,R,κ,hw,pow,first,t,tt⟩ := h
  refine ⟨f.map w,f.map R,f.map κ,
    image_omega_kp_l f.map f.inj f.full W L hw,?_,
    ⟨image_ordinal_l f.map f.inj f.full W.1 (fun _ => KP.mem_minimal_exists_d L) first.1,?_⟩,
    f.map t,forward tt⟩
  · intro X
    refine ⟨?_,?_⟩
    · intro h
      have sub := (pow (k.map X)).mp (by rw [← fk X] at h; exact f.mem.mp h)
      have vs := (image_subset_iff_l f.map f.inj f.full).mpr sub
      rwa [fk X] at vs
    · intro h
      have sub := (image_subset_iff_l k.map k.inj k.full).mpr h
      rw [kf w] at sub
      have X' := f.mem.mpr ((pow (k.map X)).mpr sub)
      rwa [fk X] at X'
  · intro α ao
    rw [← fk α] at ao ⊢
    have αo := image_ordinal_reflect_l f.map f.inj f.full V.1 ao
    refine f.mem.trans ((first.2 (k.map α) αo).trans ⟨?_,?_⟩)
    · rintro ⟨a,a'⟩
      exact ⟨f.map a,forward a'⟩
    · rintro ⟨a,a'⟩
      exact ⟨k.map a,kf (k.map α) ▸ kf w ▸ backward a'⟩

/-- All old objects, in particular every old ordinal, have a preimage
in an actual realized extension that fixes all checked ground values. -/
theorem gh_larson_realized_extension_contains_ground
    (W : N.Models ZF) (e : FullMap N M)
    {B L z : N.Domain} {H : M.Domain}
    (O : Cond_order_d N B L z) (g : Generic_d N B L z (fun p => M.mem (e.map p) H))
    (J : FullMap (extension_l N W B L z (fun p => M.mem (e.map p) H)) M)
    (fixed : ∀ a x, Gval_d N B L z (fun p => M.mem (e.map p) H) a x → J.map x = e.map a) :
    ∀ a, ∃ x, J.map x = e.map a := by
  obtain ⟨b,hb⟩ := g.inhabited
  obtain ⟨f,ev,_,_⟩ := check_map_l O W g hb
  exact fun a => ⟨f a,fixed a (f a) ((gval_check_map_l O W g hb f ev a (f a)).mpr rfl)⟩

/-- Read the very same second generic as an actual set, using the
old data present in the intermediate class and the actual coding real. -/
theorem gh_larson_second_filter_in_submodel
    (Z : M.Models ZF) (V : P.Models ZF)
    (e : FullMap N M) (j : FullMap P M) (k : FullMap N P)
    (agree : ∀ a, j.map (k.map a) = e.map a)
    {B V₀ Y T : N.Domain} {H : M.Domain} (small : M.MemberSubset H (e.map B))
    {x : P.Domain}
    (read : ∀ p, N.mem p B → (M.mem (e.map p) H ↔
      GhLarsonADRecovered (e.map V₀) (e.map Y) (e.map T) (j.map x) (e.map p))) :
    ∃ H₀, j.map H₀ = H := by
  obtain ⟨H₀,hr⟩ := gh_larson_ad_recovered_set V Z j.map j.inj j.full
    (k.map V₀) (k.map Y) (k.map T) x (k.map B)
  have hr' p : M.mem p (j.map H₀) ↔ M.mem p (e.map B) ∧
      GhLarsonADRecovered (e.map V₀) (e.map Y) (e.map T) (j.map x) p := by
    simpa only [agree] using hr p
  refine ⟨H₀,Z.1.eq_of_same_members _ _ (fun p => ⟨?_,?_⟩)⟩
  · intro h
    obtain ⟨b,bB,rfl⟩ := (e.full B p).mp ((hr' p).mp h).1
    exact (read b bB).mpr ((hr' (e.map b)).mp h).2
  · intro h
    have bB := small p h
    obtain ⟨b,bb,rfl⟩ := (e.full B p).mp bB
    exact (hr' (e.map b)).mpr ⟨bB,(read b bb).mp h⟩

/-- In the actual L[S,z] containing the whole first extension, the
same almost-disjoint real x recovers the second filter. Conversely,
that second extension contains L[S,z]. CH therefore transfers to
the genuine relative model. -/
theorem gh_larson_ch_in_join_model
    (Z : M.Models ZF) (W : N.Models ZF)
    (e : FullMap N M)
    (ordinalFull : ∀ a, M.IsOrdinal a → ∃ b, e.map b = a)
    {B L V₀ Y T : N.Domain} {H S x z A : M.Domain}
    (O : Cond_order_d N B L B) (small : M.MemberSubset H (e.map B))
    (g : Generic_d N B L B (fun p => M.mem (e.map p) H))
    (seed : Seed (M:=M) S z A)
    (k : FullMap N (relativeModel Z A)) (agree : ∀ a, (k.map a).val = e.map a)
    (xFound : GhSIn S z x)
    (read : ∀ p, N.mem p B → (M.mem (e.map p) H ↔
      GhLarsonADRecovered (e.map V₀) (e.map Y) (e.map T) x (e.map p)))
    (J : FullMap (extension_l N W B L B (fun p => M.mem (e.map p) H)) M)
    (fixed : ∀ a y, Gval_d N B L B (fun p => M.mem (e.map p) H) a y → J.map y = e.map a)
    (val : ∀ τ y, Qval_d N B L B (fun p => M.mem (e.map p) H) τ y →
      GhLarsonFibreValue e B τ H (J.map y))
    (hasS : ∃ a, J.map a = S) (hasZ : ∃ a, J.map a = z)
    (ch : CH_d (kp_pair_l (ZF.modelsKP (preserves_zf_l O W g)))) :
    CH_d (kp_pair_l (ZF.modelsKP (la_model_zf_l A Z seed.transitive))) := by
  let U := relativeModel Z A
  let zu := la_model_zf_l A Z seed.transitive
  let j : FullMap U M := ⟨Subtype.val,(la_inner_l Z seed.transitive).inj,(la_inner_l Z seed.transitive).full⟩
  let x₀ : U.Domain := ⟨x,(gh_s_in_iff Z seed).mp xFound⟩
  obtain ⟨i,ifac⟩ := gh_larson_factor_realized_extension Z W zu e j k agree J val
    (gh_larson_second_filter_in_submodel Z zu e j k agree small (x:=x₀) read)
  have ord a (ao : M.IsOrdinal a) : ∃ b, J.map b = a := by
    obtain ⟨s,rfl⟩ := ordinalFull a ao
    exact gh_larson_realized_extension_contains_ground W e O g J fixed s
  obtain ⟨l,lfac⟩ := gh_larson_constructible_seed_into_class Z (preserves_zf_l O W g) J
    ord seed hasS hasZ
  exact gh_larson_ch_of_dual_factors (preserves_zf_l O W g) zu J j i l ifac lfac ch

#print axioms gh_larson_ch_of_dual_factors
#print axioms gh_larson_realized_extension_contains_ground
#print axioms gh_larson_second_filter_in_submodel
#print axioms gh_larson_ch_in_join_model
end UltimateL.Intro.RankMarker
