import UltimateL_WoodinOrdinaryBackground
import UltimateL_WoodinDerivedHCSameReals

/-!
# Returning a hereditarily countable object through one rooted code

The bounded stage and the original real model are *both* mapped to an
ambient ZF model, which may have additional reals. Every stage real
has an original copy; the converse is not required. We use only this
one-way inclusion to return the rooted code, and use downward
absoluteness of its validity, not absoluteness of the whole real theory.
-/
namespace UltimateL.Intro.WeakCollapse.ProductLevy
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive Pmax Relative
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing

universe u v z
variable {L : Structure.{u}} {N : Structure.{v}} {V : Structure.{z}}
    (ZL : L.Models ZF) (ZN : N.Models ZF) (ZV : V.Models ZF)
    (i : FullMap L V) (j : FullMap N V)
local_alias "IL" => kp_pair_l (ZF.modelsKP ZL)
local_alias "IN" => kp_pair_l (ZF.modelsKP ZN)
local_alias "IV" => kp_pair_l (ZF.modelsKP ZV)

private theorem valid_down {A R R' : V.Domain} {v : Fin 3 → V.Domain}
    (sub : V.MemberSubset R R') (h : Rt_truth_d A R' kc_valid_t v) :
    Rt_truth_d A R kc_valid_t v :=
  ⟨h.1,fun ⟨r,hr,desc⟩ => h.2 ⟨r,sub r hr,desc⟩⟩

include ZV in
/-- It is the rooted object itself that returns. Neither full coverage
of ambient reals nor an enumeration available in the lower model is
used. The two pairing columns can be taken from a common ground. -/
theorem bounded_hc_return {v a b x : L.Domain} {w f g R : N.Domain}
    (hw : L.IsOmega v) (real : Baire_d IN w R) (dc : Dc_d IN w)
    (ab : Kc_index_d IL v a b) (fg : Kc_index_d IN w f g)
    (sw : i.map v = j.map w) (sf : i.map a = j.map f) (sg : i.map b = j.map g)
    (reach : ∀ r, Fn0_d v v r → ∃ s, N.mem s R ∧ j.map s = i.map r)
    (small : Kh_counted_d v x) :
    ∃ y, Kh_counted_d w y ∧ j.map y = i.map x := by
  obtain ⟨z,empty,zw⟩ := real.1.1.1
  obtain ⟨o,none,ov⟩ := hw.1.1
  have zero (t) : ¬ V.mem t (j.map z) := by
    intro ht
    obtain ⟨y,hy,_⟩ := (j.full z t).mp ht
    exact empty y hy
  have soz : i.map o = j.map z := ZV.1.eq_of_same_members _ _ fun t => by
    refine ⟨fun ht => ?_,fun ht => (zero t ht).elim⟩
    obtain ⟨y,hy,_⟩ := (i.full o t).mp ht
    exact (none y hy).elim
  obtain ⟨T,h,cover⟩ := small
  obtain ⟨r,D,F,rf,code⟩ := kc_object_encode_l ZL hw ov ab cover
  obtain ⟨s,sr,ss⟩ := reach r rf.1
  have upper := code.image_l ZL ZV i.map i.inj i.full
  rw [sw,soz,sf,sg,← ss] at upper
  have wn := image_omega_kp_l j.map j.inj j.full ZN (ZF.modelsKP ZV) real.1
  have idx := fg.image_l ZN ZV j.map j.inj j.full real.1
  obtain ⟨R',rr⟩ := baire_exists_l IV ZV wn
  have old y : N.mem y R ↔ Fn0_d w w y :=
    (real.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZN),fn0_function_l (ZF.modelsKP ZN)⟩
  have re y : V.mem y R' ↔ Fn0_d (j.map w) (j.map w) y :=
    (rr.2 y).trans ⟨fn0_of_function_l (ZF.modelsKP ZV),fn0_function_l (ZF.modelsKP ZV)⟩
  have sub : V.MemberSubset (j.map R) R' := by
    intro y hy
    obtain ⟨c,hc,rfl⟩ := (j.full R y).mp hy
    exact (re _).mpr (image_fn0_weak_l (ZF.modelsKP ZN) ZV.1 j.map j.inj j.full ((old c).mp hc))
  have valid := upper.valid_l ZV (A:=j.map R) wn zero (j.mem.mpr zw) re idx
    ((re _).mp (sub _ (j.mem.mpr sr)))
  let row : Fin 3 → N.Domain := fun t => [f,g,s].get t
  have eq : j.map ∘ row = (fun t : Fin 3 => [j.map f,j.map g,j.map s].get t) :=
    funext (Fin.cases rfl (Fin.cases rfl (Fin.cases rfl (fun t => Fin.elim0 t))))
  have good : Rt_truth_d R R kc_valid_t row :=
    (rt_truth_of_full_real_set j (A:=R) (R:=R) kc_valid_t row).mpr
      (eq.symm ▸ valid_down sub valid)
  obtain ⟨y,hy,D',T',F',low⟩ := kc_valid_name_l ZN real.1 dc empty zw old fg sr good
  have moved := low.image_l ZN ZV j.map j.inj j.full
  have refl := (kc_eq_truth_l ZV wn idx zero (j.mem.mpr zw)
    (A:=R') (fun t => (re t).mpr) upper upper).mpr rfl
  exact ⟨y,hy,(kc_eq_truth_l ZV wn idx zero (j.mem.mpr zw)
    (A:=R') (fun t => (re t).mpr) moved upper).mp refl⟩

#print axioms bounded_hc_return
end UltimateL.Intro.WeakCollapse.ProductLevy

