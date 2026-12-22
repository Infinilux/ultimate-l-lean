import UltimateL_SteelRelabel
import UltimateL_SteelRQProjection

/-! Transport a system along a separate embedding of the support at each
node. Both the embedding table and all rank witnesses are internal. -/

namespace UltimateL.Sealing.Measure
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Maximality UltimateL.Intro

universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

variable {w X Y p q Q G G' x : M.Domain}

include Z in
theorem push_large_image {μ ν i : M.Domain}
    (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (fi : Fn0_d (M := M) X Y i) (push : Ed_push_d X Y μ i ν) :
    ∀ B, M.mem B μ → ∃ C, M.mem C ν ∧
      ∀ y, M.mem y C → ∃ a, M.mem a B ∧ Rd_entry_d (M := M) a y i := by
  intro B hb
  obtainₛ C,hc := ⟪y ∈ Y | ∃ a ∈ B, rd_entry0_sat_l(a,y,i)⟫
  obtain ⟨D,hd⟩ := ed_pull_l Z X i C
  refine ⟨C,(push C).mpr ⟨fun y hy => ((hc y).mp hy).1,D,?_,hd⟩,
    fun y hy => ((hc y).mp hy).2⟩
  apply u.1.2.2.1 B D hb _ (fun a ha => ((hd a).mp ha).1)
  intro a ha
  have ax := u.1.1 B hb a ha
  obtain ⟨y,hy,ay⟩ := fi.2.1 a ax
  exact (hd a).mpr ⟨ax,y,(hc y).mpr ⟨hy,a,ha,ay⟩,ay⟩

def Intertwines (p q i j : M.Domain) : Prop :=
  ∀ b a, Rd_entry_d (M := M) b a p → ∀ y z,
    Rd_entry_d (M := M) b y j → Rd_entry_d (M := M) a z i →
    Rd_entry_d (M := M) y z q

def SameRanks (i f g : M.Domain) : Prop :=
  ∀ a y, Rd_entry_d (M := M) a y i → ∀ v,
    Rd_entry_d (M := M) a v f ↔ Rd_entry_d (M := M) y v g

include Z in
theorem drops_iff_push {μ ν i j f h f' h' : M.Domain}
    (u : FilterZF.Maximal_d (ℳ := M) X μ)
    (fp : Fn0_d (M := M) X X p) (fq : Fn0_d (M := M) Y Y q)
    (fi : Fn0_d (M := M) X Y i) (fj : Fn0_d (M := M) X Y j)
    (comm : Intertwines (M := M) p q i j) (push : Ed_push_d X Y μ j ν)
    (left : SameRanks (M := M) i f f') (right : SameRanks (M := M) j h h') :
    Drops (M := M) μ p f h ↔ Drops (M := M) ν q f' h' := by
  constructor
  · rintro ⟨B,hb,drop⟩
    obtain ⟨C,hc,read⟩ := push_large_image Z u fj push B hb
    refine ⟨C,hc,fun y hy => ?_⟩
    obtain ⟨b,bB,by'⟩ := read y hy
    obtain ⟨a,r,s,ba,ar,bs,lt⟩ := drop b bB
    obtain ⟨z,_,az⟩ := fi.2.1 a (fp.bound_l ba).2
    exact ⟨z,r,s,comm b a ba y z by' az,(left a z az r).mp ar,(right b y by' s).mp bs,lt⟩
  · rintro ⟨C,hc,drop⟩
    obtain ⟨_,B,hb,read⟩ := (push C).mp hc
    refine ⟨B,hb,fun b h => ?_⟩
    obtain ⟨bx,y,yC,by'⟩ := (read b).mp h
    obtain ⟨z,r,s,yz,zr,ys,lt⟩ := drop y yC
    obtain ⟨a,ax,ba⟩ := fp.2.1 b bx
    obtain ⟨t,_,at'⟩ := fi.2.1 a ax
    obtain rfl := unique_edge fq yz (comm b a ba y t by' at')
    exact ⟨a,r,s,ba,(left a _ at' r).mpr zr,(right b y by' s).mpr ys,lt⟩

#print axioms drops_iff_push
end UltimateL.Sealing.Measure
