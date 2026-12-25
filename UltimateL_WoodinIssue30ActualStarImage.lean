import UltimateL_WoodinIssue30CodedGround
/-!
# Tables are actual extension reals in a common ambient model

The two directions use the same full embedding, not merely membership
in some generic extension. The point x is not required to be old.
-/
namespace UltimateL.Intro.WeakCollapse.Steel66
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
open Steel67 FiniteShell Relative ProductLevy
universe u v
variable {M : Structure.{u}} {W : Structure.{v}} (Z : M.Models ZF) (z : W.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
local_alias "J" => kp_pair_l (ZF.modelsKP z)
variable {X H : M.Domain} {P R : W.Domain} (e : FullMap W M)


variable {w : W.Domain} {G : W.Domain → Prop}
local_alias "E" => extension_l W z P R P G

include Z in
theorem Table.image (O : Cond_order_d W P R P) (gen : Generic_d W P R P G)
    (d : FullMap E M) (base : ∀ a x, Gval_d W P R P G a x → d.map x = e.map a)
    (w : W.Domain) (x : M.Domain) :
    (Fn0_d (M:=M) (e.map w) (e.map w) x ∧
      ∃ A, W.IsCartesianProduct J A w w ∧ Table e A G x) ↔
    ∃ y u, Gval_d W P R P G w u ∧ Fn0_d (M:=E) u u y ∧ d.map y = x := by
  have kw := ZF.modelsKP z
  have km := ZF.modelsKP Z
  have ke := ZF.modelsKP (preserves_zf_l O z gen)
  constructor
  · rintro ⟨fx,A,sq,read⟩
    have sub := real_subset km kw e sq fx
    obtain ⟨j,y,ground,sy,trace⟩ := (Table.subvalue z G e O gen A x sub).mp read
    have fy := ((trace_real km kw ke e j sq fx y).mp ⟨sy,trace⟩).1
    have id a := base _ _ (ground a)
    refine ⟨y,j.map w,ground w,fy,Z.1.eq_of_same_members _ _ ?_⟩
    intro a
    constructor
    · intro h
      obtain ⟨v,hv,rfl⟩ := (d.full y a).mp h
      obtain ⟨b,_,rfl⟩ := (j.full A v).mp (sy _ hv)
      rw [id]
      exact (trace b).mp hv
    · intro h
      obtain ⟨b,_,rfl⟩ := (e.full A a).mp (sub _ h)
      exact (d.full y _).mpr ⟨j.map b,(trace b).mpr h,id b⟩
  · rintro ⟨y,u,gu,fy,rfl⟩
    obtain ⟨p,hp⟩ := gen.inhabited
    obtain ⟨l,ck,full,inj⟩ := check_map_l O z gen hp
    let j : FullMap W E := ⟨l,inj,full⟩
    have ground a : Gval_d W P R P G a (j.map a) :=
      (gval_check_map_l O z gen hp l ck a (l a)).mpr rfl
    obtain rfl := gu.unique_l O z gen (ground w)
    have fx : Fn0_d (M:=M) (e.map w) (e.map w) (d.map y) := by
      rw [←base w _ (ground w)]
      exact fn0_of_function_l km (image_function_l d.map d.inj d.full (fn0_function_l ke fy))
    obtainₛ A,sq := ⟪w × w⟫ using J
    refine ⟨fx,A,sq,(Table.subvalue z G e O gen A _ (real_subset km kw e sq fx)).mpr
      ⟨j,y,ground,real_subset ke kw j sq fy,?_⟩⟩
    intro a
    rw [←base a _ (ground a)]
    exact d.mem.symm

/-- The first-order two-sorted reading used by the small shells.
The existential witnesses for the square and the table belong to W. -/
def OldRead (kw : W.Models KP) (G : W.Domain → Prop) (w Λ : W.Domain) (x : M.Domain) :=
  ∃ a A B S D, W.mem a Λ ∧ Standard kw w a A B S ∧
    W.IsCartesianProduct (kp_pair_l kw) D w w ∧ Table e D (fun p => W.mem p B ∧ G p) x

section
variable (C : W.Models ZFC)
local_alias "ZW" => ZFC.models_zf_l C
local_alias "FW" => extension_l W ZW P R P G
variable {Λ A : W.Domain}
include Z

theorem star_image (L : Levy ZW w Λ A P R) (hw : W.IsOmega w)
    (od : W.IsOrdinal Λ) (gen : Generic_d W P R P G)
    (d : FullMap FW M) (base : ∀ a x, Gval_d W P R P G a x → d.map x = e.map a)
    (x : M.Domain) :
    (Fn0_d (M:=M) (e.map w) (e.map w) x ∧ OldRead e (ZF.modelsKP ZW) G w Λ x) ↔
    ∃ y, StandardRStar ZW w Λ P R G y ∧ d.map y = x := by
  have step {a A B S} (al : W.mem a Λ) (low : Levy ZW w a A B S) :
      (Fn0_d (M:=M) (e.map w) (e.map w) x ∧
        ∃ D, W.IsCartesianProduct (kp_pair_l (ZF.modelsKP ZW)) D w w ∧
          Table e D (fun p => W.mem p B ∧ G p) x) ↔
      ∃ y, Born ZW w B S P R (fun p => W.mem p B ∧ G p) G y ∧ d.map y = x := by
    obtain ⟨small,i,keep⟩ := levy_step C low L (od.mem al) (od.transitive _ al) hw gen
    let F := extension_l W ZW B S B (fun p => W.mem p B ∧ G p)
    let m : FullMap F M := (show FullMap F FW from ⟨i,keep.inj,keep.full⟩).composed d
    have mb : ∀ a y, Gval_d W B S B (fun p => W.mem p B ∧ G p) a y → m.map y = e.map a := by
      rintro a y ⟨b,t,hb,ct,val⟩
      exact base _ (i y) ⟨b,t,hb.2,ct,keep.values y t val⟩
    apply (Table.image Z ZW e (Levy.poset ZW low) small m mb w x).trans
    constructor
    · rintro ⟨y,u,h,fy,out⟩
      exact ⟨i y,(born_iff ZW keep _).mpr ⟨y,u,h,fy,rfl⟩,out⟩
    · rintro ⟨y,old,out⟩
      obtain ⟨v,u,h,fv,rfl⟩ := (born_iff ZW keep y).mp old
      exact ⟨v,u,h,fv,out⟩
  constructor
  · rintro ⟨fx,a,K,B,S,D,al,std,sq,t⟩
    have low := (as_standard ZW).mp std
    obtain ⟨y,born,out⟩ := (step al low).mp ⟨fx,D,sq,t⟩
    exact ⟨y,⟨a,K,B,S,al,low,(levy_step C low L (od.mem al)
      (od.transitive _ al) hw gen).1,born⟩,out⟩
  · rintro ⟨y,⟨a,K,B,S,al,low,_,born⟩,out⟩
    obtain ⟨fx,D,sq,t⟩ := (step al low).mpr ⟨y,born,out⟩
    exact ⟨fx,a,K,B,S,D,al,(as_standard ZW).mpr low,sq,t⟩
end

#print axioms Table.image
#print axioms star_image
end UltimateL.Intro.WeakCollapse.Steel66
