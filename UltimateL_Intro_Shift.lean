import UltimateL_Intro_AlternativeMap

/-!
# Continuous removal and addition of initial digits

An internal real can be shifted and prefixed without choice. The shift
test is bounded, so the graph can also be read in a smaller model.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


set_predicate Shift / shift_m (w x y) in M :=
  ⟪∀ i ∈ w, ∀ j ∈ w, KP.succ0_sat_l(j,i) → (∀ a ∈ w,
    rd_entry0_sat_l(i,a,y) ↔ rd_entry0_sat_l(j,a,x))⟫

theorem shift_delta {d} (w x y : Term d) : (shift_m w x y).IsDelta0 :=
  .forallMem _ <| .forallMem _ <| .imp (KP.succ0_delta_l ..) <|
    .forallMem _ <| .iff (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)

theorem shift_image (Z : M.Models ZF) (ZN : N.Models ZF)
    {e : N.Domain → M.Domain} (inner : Im_d e) {w x y : N.Domain} :
    Shift (M := N) w x y ↔ Shift (M := M) (e w) (e x) (e y) := by
  let ρ : Env N 3 := ⟨fun i => [w,x,y].get i,fun _ => x⟩
  exact (shift_sat_l ZN.1 ρ (.bound 0) (.bound 1) (.bound 2)).symm.trans
    ((delta0_image_l e inner.inj inner.full (shift_delta ..) ρ).trans
      (shift_sat_l Z.1 (image_env_l e ρ) (.bound 0) (.bound 1) (.bound 2)))

variable (Z : M.Models ZF) {w z R a x y y' X T f : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable (reals : Baire_d I w R)
include reals

theorem prepend_real (hz : ∀ i, ¬M.mem i z) (ha : M.mem a w) (hy : M.mem y R) :
    ∃ x, M.mem x R ∧ Rd_entry_d z a x ∧ Shift (M := M) w x y := by
  obtain ⟨x,fx,p⟩ := cons_omega_l I Z reals.1 hz ha ((reals.2 y).mp hy)
  exact ⟨x,(reals.2 x).mpr fx,(p.2 z a).mpr (.inl ⟨rfl,rfl⟩),fun _ hi _ _ sj _ _ =>
    (Cons_d.successor_l I Z reals.1 hz hi sj p).symm⟩

theorem shift_exists (hx : M.mem x R) : ∃ y, M.mem y R ∧ Shift (M := M) w x y := by
  obtain ⟨z,hz,_⟩ := reals.1.1.1
  obtain ⟨_,y,_,fy,p⟩ := tail_omega_l I Z reals.1 hz ((reals.2 x).mp hx)
  exact ⟨y,(reals.2 y).mpr fy,fun _ hi _ _ sj _ _ =>
    (Cons_d.successor_l I Z reals.1 hz hi sj p).symm⟩

theorem shift_unique (hy : M.mem y R) (hy' : M.mem y' R)
    (h : Shift (M := M) w x y) (h' : Shift (M := M) w x y') : y = y' := by
  have fy := (reals.2 y).mp hy
  have fy' := (reals.2 y').mp hy'
  apply fy.1.1.eq_of_pairMember_iff Z.1 fy'.1.1
  intro i a
  constructor
  · intro e
    have hi := fy.input_mem_of_pairMember e
    have ha := fy.output_mem_of_pairMember e
    obtain ⟨j,sj,hj⟩ := reals.1.1.2 i hi
    exact (h' i hi j hj sj a ha).mpr ((h i hi j hj sj a ha).mp e)
  · intro e
    have hi := fy'.input_mem_of_pairMember e
    have ha := fy'.output_mem_of_pairMember e
    obtain ⟨j,sj,hj⟩ := reals.1.1.2 i hi
    exact (h i hi j hj sj a ha).mpr ((h' i hi j hj sj a ha).mp e)


/-- Composition of any continuous f with the shift. -/
theorem shift_continuous (hf : Continuous (M := M) w R X T f) :
    ∃ g, Continuous (M := M) w R X T g ∧
      ∀ u, M.mem u X → ∀ x, Rd_entry_d u x f →
        ∀ y, Rd_entry_d u y g → Shift (M := M) w x y := by
  have ff := fn0_function_l (ZF.modelsKP Z) hf.1
  obtainₛ (point) g,fg,eg := ⟪u ∈ X ↦ y ∈ R | y ∈ R ∧
    (∃ x ∈ R, Rd_entry_d(u,x,f) ∧ Shift(w,x,y))⟫ using I
  case total =>
    intro u hu
    obtain ⟨x,hx,ex⟩ := ff.2.2 u hu
    obtain ⟨y,hy,sy⟩ := shift_exists Z reals hx
    exact ⟨y,hy,x,hx,ex,sy⟩
  case unique =>
    rintro u _ y v ⟨hy,x,_,ex,sy⟩ ⟨hv,t,_,et,st⟩
    obtain rfl := ff.1.2 u x t ex et
    exact shift_unique Z reals hy hv sy st
  have agree (u x y : M.Domain) (ex : Rd_entry_d u x f) (ey : Rd_entry_d u y g) :
      Shift (M := M) w x y := by
    obtain ⟨_,_,t,_,et,st⟩ := (eg u y).mp ey
    exact ff.1.2 u t x et ex ▸ st
  refine ⟨g,⟨fn0_of_function_l _ fg,?_⟩,fun u _ x ex y ey => agree u x y ex ey⟩
  intro i hi a ha
  obtain ⟨j,sj,hj⟩ := reals.1.1.2 i hi
  obtain ⟨U,hU,op⟩ := hf.2 j hj a ha
  refine ⟨U,hU,fun u hu => (op u hu).trans ?_⟩
  constructor
  · rintro ⟨x,_,ex,ax⟩
    obtain ⟨y,hy,ey⟩ := fg.2.2 u hu
    exact ⟨y,hy,ey,(agree u x y ex ey i hi j hj sj a ha).mpr ax⟩
  · rintro ⟨y,_,ey,ay⟩
    obtain ⟨x,hx,ex⟩ := ff.2.2 u hu
    exact ⟨x,hx,ex,(agree u x y ex ey i hi j hj sj a ha).mp ay⟩

end UltimateL.Intro.Wadge
