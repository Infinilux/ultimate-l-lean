import UltimateL_Woodin44ODHodForcing
import UltimateL_Woodin44ODProductSlice
import YesMetaZFC.Model.Forcing.Order.GlobalDense

/-! Ordinary product genericity from point filters and the shared
second generic, for the *actual relative-HOD ground*. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal
set_option maxHeartbeats 1250000
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhCjFilt {M : Structure.{0}} (p I₀ : M.Domain) (Z : M.Models ZF)
    (F : M.Domain → Prop) : Prop where
  proper : ∀ i, F i → M.mem i I₀
  inhabited : ∃ i, F i
  up : ∀ i j, F i → M.mem j I₀ → GhCjStronger Z p i j → F j
  directed : ∀ i j, F i → F j → ∃ k, F k ∧ GhCjStronger Z p k i ∧ GhCjStronger Z p k j

include Z
theorem gh_cj_point_filter {p X I₀ a F : M.Domain} (ox : Ob_d p X) (ax : M.mem a X)
    (c : GhCjCodePool Z p X I₀)
    (fr : ∀ i, M.mem i F ↔ M.mem i I₀ ∧ ∃ B, GhCjODMin Z p B i ∧ M.mem a B) :
    GhCjFilt p I₀ Z (fun i => M.mem i F) := by
  obtain ⟨o,oo,allpoints⟩ := gh_vopenka_all_points Z ox
  obtain ⟨g,gr,top,_,direct,_⟩ := allpoints a ax
  have prop (i) (h : M.mem i F) := ((fr i).mp h).1
  have raw {i B} (fi : M.mem i F) (bi : GhCjODMin Z p B i) : M.mem B g := by
    obtain ⟨B',B'o,B'i⟩ := (c i).mp (prop i fi)
    have eq₁ : B'=B := ob_eval_unique_l J Z B'i.1 bi.1
    subst B'
    obtain ⟨_,b,bcode,ab⟩ := (fr i).mp fi
    have eq₂ : b=B := ob_eval_unique_l J Z bcode.1 bi.1
    subst b
    exact (gr B).mpr ⟨(oo B).mpr B'o,ab⟩
  obtain ⟨t,xt⟩ := gh_cj_od_minimum Z ox
  have xtop : M.mem t I₀ := (c t).mpr ⟨X,(oo X).mp ((gr X).mp top).1,xt⟩
  refine ⟨prop,⟨t,(fr t).mpr ⟨xtop,X,xt,ax⟩⟩,?_,?_⟩
  · rintro i j fi ji ⟨A,B,ai,bj,ab⟩
    exact (fr j).mpr ⟨ji,B,bj,ab a ((gr A).mp (raw fi ai)).2⟩
  · intro i j fi fj
    obtain ⟨A,_,ai⟩ := (c i).mp (prop i fi)
    obtain ⟨B,_,bj⟩ := (c j).mp (prop j fj)
    obtain ⟨V,vg,va,vb⟩ := direct A B (raw fi ai) (raw fj bj)
    have vo := (oo V).mp ((gr V).mp vg).1
    obtain ⟨k,vk⟩ := gh_cj_od_minimum Z vo.1
    exact ⟨k,(fr k).mpr ⟨(c k).mpr ⟨V,vo,vk⟩,V,vk,((gr V).mp vg).2⟩,
      ⟨V,A,vk,ai,va⟩,⟨V,B,vk,bj,vb⟩⟩

theorem gh_cj_from_generic {p I₀ S : M.Domain} {H : M.Domain → Prop}
    (g : Generic_d M I₀ S I₀ H)
    (edge : ∀ i j, Entry_d M i j S ↔ M.mem i I₀ ∧ M.mem j I₀ ∧ GhCjStronger Z p i j) :
    GhCjFilt p I₀ Z H := by
  refine ⟨fun i h => (g.proper i h).1,g.inhabited,?_,?_⟩
  · intro i j h ji ij
    exact g.upward i j h ji ((edge i j).mpr ⟨(g.proper i h).1,ji,ij⟩)
  · intro i j h k
    obtain ⟨r,rr,ri,rj⟩ := g.directed i j h k
    exact ⟨r,rr,((edge r i).mp ri).2.2,((edge r j).mp rj).2.2⟩

def GhCjPairFilter {N : Structure.{0}} (F H : N.Domain → Prop) (k : N.Domain) : Prop :=
  ∃ a b, KPair_d N k a b ∧ F a ∧ H b

/-- A completely native product filter belongs to the usual forcing
truth framework: local density is obtained by globalizing below an
accepted condition. No countability or construction of Q used here. -/
theorem gh_cj_pair_generic {P S J₂ S₂ : M.Domain}
    (pr : Prod_d Z P S P S J₂ S₂) (O : Cond_order_d M J₂ S₂ J₂)
    {F H : M.Domain → Prop}
    (proper : ∀ a, F a ∨ H a → M.mem a P)
    (inh : (∃ a, F a) ∧ ∃ b, H b)
    (upF : ∀ a b, F a → M.mem b P → Entry_d M a b S → F b)
    (upH : ∀ a b, H a → M.mem b P → Entry_d M a b S → H b)
    (dirF : ∀ a b, F a → F b → ∃ k, F k ∧ Entry_d M k a S ∧ Entry_d M k b S)
    (dirH : ∀ a b, H a → H b → ∃ k, H k ∧ Entry_d M k a S ∧ Entry_d M k b S)
    (hit : ∀ D, Dense_set_d M J₂ S₂ J₂ D → ∃ k, GhCjPairFilter F H k ∧ M.mem k D) :
    Generic_d M J₂ S₂ J₂ (GhCjPairFilter F H) := by
  have cp k (g : GhCjPairFilter F H k) : M.mem k J₂ := by
    obtain ⟨a,b,ab,aa,bb⟩ := g
    exact (pr.pair k).mpr ⟨a,proper a (.inl aa),b,proper b (.inr bb),ab⟩
  have non k (kp : M.mem k J₂) : k ≠ J₂ := fun eq => KP.mem_irrefl_d K J₂ (eq ▸ kp)
  have directed k l (kg : GhCjPairFilter F H k) (lg : GhCjPairFilter F H l) :
      ∃ u, GhCjPairFilter F H u ∧ Entry_d M u k S₂ ∧ Entry_d M u l S₂ := by
    have kk := cp k kg
    have ll := cp l lg
    obtain ⟨a,b,kab,af,bh⟩ := kg
    obtain ⟨c,d,lcd,cf,dh⟩ := lg
    obtain ⟨s,sf,sa,sc⟩ := dirF a c af cf
    obtain ⟨t,th,tb,td⟩ := dirH b d bh dh
    obtain ⟨u,ust⟩ := J.total s t
    have ug : GhCjPairFilter F H u := ⟨s,t,ust,sf,th⟩
    exact ⟨u,ug,(pr.pair_order_l Z (cp u ug) kk ust kab).mpr ⟨sa,tb⟩,
      (pr.pair_order_l Z (cp u ug) ll ust lcd).mpr ⟨sc,td⟩⟩
  refine ⟨fun k kg => ⟨cp k kg,non k (cp k kg)⟩,?_,?_,directed,?_⟩
  · obtain ⟨⟨a,fa⟩,b,hb⟩ := inh
    obtain ⟨c,ab⟩ := J.total a b
    exact ⟨c,a,b,ab,fa,hb⟩
  · intro k l kg lp kl
    have kk := cp k kg
    obtain ⟨a,b,kab,af,bh⟩ := kg
    obtain ⟨a',ap,b',bp,lab⟩ := (pr.pair l).mp lp
    obtain ⟨aa,bb⟩ := (pr.pair_order_l Z kk lp kab lab).mp kl
    exact ⟨a',b',lab,upF a a' af ap aa,upH b b' bh bp bb⟩
  · intro k kg D dense
    obtain ⟨A,da,read⟩ := dense_globalize_l Z O (cp k kg) dense
    obtain ⟨l,lg,la⟩ := hit A da
    rcases ((read l).mp la).2.2 with n | r
    · obtain ⟨u,ug,ul,uk⟩ := directed l k lg kg
      exact (n ⟨u,⟨cp u ug,non u (cp u ug),ul⟩,uk⟩).elim
    · exact ⟨l,lg,r.2⟩

#print axioms gh_cj_point_filter
#print axioms gh_cj_pair_generic
end UltimateL.Intro.RankMarker


