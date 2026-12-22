import UltimateL_Intro_ThetaDiagonal

/-!
# Moving a surjection and its strict preorder

The argument needs the relation in the source model and the ordinal
presentation in the target model. It does not require a coded
surjection chosen uniformly in the source.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}

section Transport

variable (Z : M.Models ZF) (ZN : N.Models ZF) {e : M.Domain → N.Domain}
    (ei : Function.Injective e)
    (ef : ∀ a y, N.mem y (e a) ↔ ∃ x, M.mem x a ∧ e x = y) {f R α : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP ZN)

include ei ef in
theorem move_onto (onto : M.IsSetSurjectiveOnto I f R α) :
    N.IsSetSurjectiveOnto J (e f) (e R) (e α) := by
  intro j hj
  obtain ⟨i,hi,rfl⟩ := (ef α j).mp hj
  obtain ⟨x,hx,xi⟩ := onto i hi
  exact ⟨e x,(image_member_l e ei ef).mpr hx,
    (image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1 x i f).mp xi⟩

include ei ef ZN in
theorem move_below (fn : M.IsSetFunctionFromTo I f R α)
    {x y} (hx : M.mem x R) (hy : M.mem y R) :
    Below (M := M) f x y ↔ Below (M := N) (e f) (e x) (e y) := by
  obtain ⟨i,_,xi⟩ := fn.2.2 x hx
  obtain ⟨j,_,yj⟩ := fn.2.2 y hy
  have gn := KP.kp_function_from_to_image_l (ZF.modelsKP Z) (ZF.modelsKP ZN) e ei ef fn
  have edge a b := image_entry_iff_l e ei ef (KP.exists_pair (ZF.modelsKP Z)) ZN.1 a b f
  exact (below_iff Z fn xi yj).trans ((image_member_l e ei ef).symm.trans
    (below_iff ZN gn ((edge x i).mp xi) ((edge y j).mp yj)).symm)

include Z in
theorem below_set (R f : M.Domain) :
    ∃ Q, ∀ x, M.mem x R → ∀ y, M.mem y R →
      (Rd_entry_d x y Q ↔ Below (M := M) f x y) := by
  obtainₛ P,hp := ⟪R × R⟫ using I
  obtainₛ Q,hq := ⟪p ∈ P | ∃ x ∈ R, ∃ y ∈ R, kpair0_sat_l(p,x,y) ∧ Below(f,x,y)⟫
  refine ⟨Q,fun x hx y hy => ⟨?_,?_⟩⟩
  · rintro ⟨p,hxy,pq⟩
    obtain ⟨_,x',_,y',_,hxy',ok⟩ := (hq p).mp pq
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M hxy hxy'
    exact ok
  · intro ok
    obtain ⟨p,hxy⟩ := (kp_pair_l (ZF.modelsKP Z)).total x y
    exact ⟨p,hxy,(hq p).mpr ⟨(hp p).mpr ⟨x,hx,y,hy,hxy⟩,x,hx,y,hy,hxy,ok⟩⟩
end Transport

variable (Z : M.Models ZF) {R A B S T : M.Domain}
    (s : Seed (M := M) A R S) (t : Seed (M := M) B R T)


include s t in
/-- The two models are compared as structures, not just as sets of sets. -/
theorem common_map (mem : La_d T A) :
    ∃ i : FullMap (relativeModel Z S) (relativeModel Z T), ∀ x, (i.map x).val = x.val := by
  let W := la_model_zf_l T Z t.transitive
  let a : (relativeModel Z T).Domain := ⟨A,mem⟩
  have k := la_inner_l Z t.transitive
  obtain ⟨U,hu⟩ := seed_exists W a (t.real Z)
  have eq := s.unique Z (hu.image Z W k)
  obtain ⟨f,cls,comm⟩ := nested_jensen Z W k s.transitive U (fun _ => by rw [eq])
  exact ⟨⟨f,cls.inj,cls.full⟩,comm⟩

theorem Cover.presents {b} (cover : Cover Z S t b)
    (i : FullMap (relativeModel Z S) (relativeModel Z T))
    (comm : ∀ x, (i.map x).val = x.val)
    {α f : (relativeModel Z S).Domain}
    (ord : (relativeModel Z S).IsOrdinal α)
    (fn : (relativeModel Z S).IsSetFunctionFromTo
      (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z s.transitive))) f (s.real Z) α)
    (onto : (relativeModel Z S).IsSetSurjectiveOnto
      (kp_pair_l (ZF.modelsKP (la_model_zf_l S Z s.transitive))) f (s.real Z) α) :
    ∃ c, (relativeModel Z T).mem c (t.real Z) ∧
      Presents b (t.real Z) (param Z t) c (i.map α) := by
  let L := la_model_zf_l S Z s.transitive
  let W := la_model_zf_l T Z t.transitive
  let k := la_inner_l Z s.transitive
  have eqr : i.map (s.real Z) = t.real Z := Subtype.ext (comm _)
  have o := (KP.kp_ord_image_l (ZF.modelsKP L) (ZF.modelsKP W) i.map i.inj i.full).mp ord
  have gn := KP.kp_function_from_to_image_l (ZF.modelsKP L) (ZF.modelsKP W) i.map i.inj i.full fn
  obtain ⟨Q,hQ⟩ := below_set L (s.real Z) f
  obtain ⟨c,hc,law⟩ := cover Q.val Q.property
  rw [← eqr] at law hc ⊢
  refine ⟨c,hc,o,i.map f,fn0_of_function_l _ gn,move_onto L W i.inj i.full onto,?_⟩
  intro y hy z hz
  obtain ⟨x,hx,rfl⟩ := (i.full (s.real Z) y).mp hy
  obtain ⟨u,hu,rfl⟩ := (i.full (s.real Z) z).mp hz
  have edge := image_entry_iff_l (M := relativeModel Z S) (N := M)
    Subtype.val k.inj k.full (KP.exists_pair (ZF.modelsKP L)) Z.1 x u Q
  refine (law _ hy _ hz).trans ?_
  rw [comm x, comm u]
  exact edge.symm.trans ((hQ _ hx _ hu).trans (move_below L W i.inj i.full fn hx hu))

end UltimateL.Intro.Wadge
