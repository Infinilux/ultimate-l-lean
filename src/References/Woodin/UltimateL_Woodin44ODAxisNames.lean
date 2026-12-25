import UltimateL_Woodin44ODWeightedName
import UltimateL_Woodin44ODHodPair
import UltimateL_Woodin44ODDigitNames

/-! Native two-coordinate names and their actual extensional readback.
The right name is literally the same name for all left point-filters. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive
open UltimateL.Sealing
variable {M N : Structure.{0}} (W : N.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP W)

include W
theorem gh_cj_left_name {P S J₂ S₂ b : N.Domain}
    (pr : Prod_d W P S P S J₂ S₂) (hb : N.mem b J₂) (X D : N.Domain) :
    ∃ τ, Name_d N J₂ τ ∧
      ∀ {A B : N.Domain → Prop} (_O : Cond_order_d N J₂ S₂ J₂)
        (_g : Generic_d N J₂ S₂ J₂ (GhCjPairFilter A B)) (_gb : GhCjPairFilter A B b)
        (_pa : ∀ i, A i → N.mem i P) (_pb : ∀ j, B j → N.mem j P)
        (i : FullMap N M) (j : FullMap (extension_l N W J₂ S₂ J₂ (GhCjPairFilter A B)) M)
        (_old : ∀ a y, Gval_d N J₂ S₂ J₂ (GhCjPairFilter A B) a y → j.map y=i.map a)
        (r : (extension_l N W J₂ S₂ J₂ (GhCjPairFilter A B)).Domain),
        Qval_d N J₂ S₂ J₂ (GhCjPairFilter A B) τ r →
        ∀ t, M.mem t (j.map r) ↔ ∃ d k, N.mem d X ∧ A k ∧ Rd_entry_d d k D ∧ i.map d=t := by
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct W I X J₂
  obtainₛ F,sf := ⟪h ∈ K | ∃ d c i j, kpair0_sat_l(h,d,c) ∧ kpair0_sat_l(c,i,j) ∧ rd_entry0_sat_l(d,i,D)⟫ using I
  have Fread {d c i j} (dx : N.mem d X) (cj : N.mem c J₂) (ij : KPair_d N c i j) :
      Rd_entry_d d c F ↔ Rd_entry_d d i D := by
    constructor
    · rintro ⟨h,hc,hf⟩
      obtain ⟨_,d',c',i',j',h',k',v⟩ := (sf h).mp hf
      obtain ⟨rfl,rfl⟩ := I.injective hc h'
      obtain ⟨rfl,rfl⟩ := I.injective ij k'
      exact v
    · intro v
      obtain ⟨h,hc⟩ := I.total d c
      exact ⟨h,hc,(sf h).mpr ⟨(hK h).mpr ⟨d,dx,c,cj,hc⟩,d,c,i,j,hc,ij,v⟩⟩
  obtain ⟨τ,nt,edge⟩ := gh_cj_weighted_name W hb X F
  refine ⟨τ,nt,?_⟩
  intro A B O g gb pa pb i j old r vr t
  have rd := gh_cj_weighted_name_read W O g gb edge i j old vr t
  refine rd.trans ⟨?_,?_⟩
  · rintro ⟨d,c,dx,⟨a,k,ck,aa,bk⟩,fc,im⟩
    exact ⟨d,a,dx,aa,(Fread dx ((pr.pair c).mpr ⟨a,pa _ aa,k,pb _ bk,ck⟩) ck).mp fc,im⟩
  · rintro ⟨d,k,dx,hk,kD,im⟩
    obtain ⟨a,h,_,aa,bh⟩ := gb
    obtain ⟨c,cp⟩ := I.total k h
    have cg : GhCjPairFilter A B c := ⟨_,_,cp,hk,bh⟩
    exact ⟨d,c,dx,cg,(Fread dx (g.proper c cg).1 cp).mpr kD,im⟩

theorem gh_cj_right_name {P S J₂ S₂ b : N.Domain}
    (pr : Prod_d W P S P S J₂ S₂) (hb : N.mem b J₂) (X D : N.Domain) :
    ∃ τ, Name_d N J₂ τ ∧
      ∀ {A B : N.Domain → Prop} (_O : Cond_order_d N J₂ S₂ J₂)
        (_g : Generic_d N J₂ S₂ J₂ (GhCjPairFilter A B)) (_gb : GhCjPairFilter A B b)
        (_pa : ∀ i, A i → N.mem i P) (_pb : ∀ j, B j → N.mem j P)
        (i : FullMap N M) (j : FullMap (extension_l N W J₂ S₂ J₂ (GhCjPairFilter A B)) M)
        (_old : ∀ a y, Gval_d N J₂ S₂ J₂ (GhCjPairFilter A B) a y → j.map y=i.map a)
        (r : (extension_l N W J₂ S₂ J₂ (GhCjPairFilter A B)).Domain),
        Qval_d N J₂ S₂ J₂ (GhCjPairFilter A B) τ r →
        ∀ t, M.mem t (j.map r) ↔ ∃ d k, N.mem d X ∧ B k ∧ Rd_entry_d d k D ∧ i.map d=t := by
  obtain ⟨K,hK⟩ := ZF.exists_cartesianProduct W I X J₂
  obtainₛ F,sf := ⟪h ∈ K | ∃ d c i j, kpair0_sat_l(h,d,c) ∧ kpair0_sat_l(c,i,j) ∧ rd_entry0_sat_l(d,j,D)⟫ using I
  have Fread {d c i j} (dx : N.mem d X) (cj : N.mem c J₂) (ij : KPair_d N c i j) :
      Rd_entry_d d c F ↔ Rd_entry_d d j D := by
    constructor
    · rintro ⟨h,hc,hf⟩
      obtain ⟨_,d',c',i',j',h',k',v⟩ := (sf h).mp hf
      obtain ⟨rfl,rfl⟩ := I.injective hc h'
      obtain ⟨rfl,rfl⟩ := I.injective ij k'
      exact v
    · intro v
      obtain ⟨h,hc⟩ := I.total d c
      exact ⟨h,hc,(sf h).mpr ⟨(hK h).mpr ⟨d,dx,c,cj,hc⟩,d,c,i,j,hc,ij,v⟩⟩
  obtain ⟨τ,nt,edge⟩ := gh_cj_weighted_name W hb X F
  refine ⟨τ,nt,?_⟩
  intro A B O g gb pa pb i j old r vr t
  have rd := gh_cj_weighted_name_read W O g gb edge i j old vr t
  refine rd.trans ⟨?_,?_⟩
  · rintro ⟨d,c,dx,⟨a,k,ck,aa,bk⟩,fc,im⟩
    exact ⟨d,k,dx,bk,(Fread dx ((pr.pair c).mpr ⟨a,pa _ aa,k,pb _ bk,ck⟩) ck).mp fc,im⟩
  · rintro ⟨d,k,dx,hk,kD,im⟩
    obtain ⟨a,h,_,aa,bh⟩ := gb
    obtain ⟨c,cp⟩ := I.total a k
    have cg : GhCjPairFilter A B c := ⟨_,_,cp,aa,hk⟩
    exact ⟨d,c,dx,cg,(Fread dx (g.proper c cg).1 cp).mpr kD,im⟩

#print axioms gh_cj_left_name
#print axioms gh_cj_right_name
end UltimateL.Intro.RankMarker
