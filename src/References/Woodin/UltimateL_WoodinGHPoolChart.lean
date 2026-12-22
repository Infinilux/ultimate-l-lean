import UltimateL_WoodinGHRowPool

/-! Read every row of the whole degree class from the same real space.
A code consists of a signed reduction, a real parameter, and a finite word. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open InnerModel.Relative UltimateL.Intro.Remark44.Bounded UltimateL.Intro.Wadge
open UltimateL.Intro.WeakCollapse
variable {ω R A S θ P I C F Y q V : M.Domain} (real : Baire_d J ω R)
    (sub : M.MemberSubset A R) (seed : Seed (M := M) A R S)
    (all : ∀ x, La_d S x) (th : Theta J R θ)
    (index : Fseq_space_d J ω ω I)
    (minimum : ∀ T, Fseq_space_d J ω ω T → GhDegreeMinimum Z R T)

variable {b : Basis M} (basis : b.Valid Z R)

set_predicate GhPoolKey / ghPoolKey_m (w R T U V E d A q I H z X) in M using Z, Z.1, J :=
  ⟪∃ c t r j, GhSplit(w,z,c,t) ∧ GhSplit(w,t,r,j) ∧
    ∃ B, GhReadCone(w,R,T,U,V,E,d,A,c,B) ∧ ∃ s, rd_entry0_sat_l(j,s,H) ∧
      ∃ F C, GhValue(q,B,r,F) ∧ Fn0_d(I,C,F) ∧ rd_entry0_sat_l(s,X,F)⟫

include basis in
theorem gh_pool_chart {D : M.Domain} (idx : Fseq_space_d J b.w b.w I)
    (ay : M.mem A Y) (cover : ∀ B C, M.mem B Y → M.mem C Y → GhSignedReducible Z R b.T B C)
    (rows : ∀ X, M.mem X D → GhPoolRow Z R Y q I X) :
    ∃ G, M.IsSetFunction J G ∧ ∀ X, M.mem X D → ∃ z, M.mem z R ∧ Rd_entry_d z X G := by
  obtain ⟨H,unique,name⟩ := gh_prefix_chart Z basis.reals idx
  let w := b.w
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let d := b.d
  obtainₛ W,law := ⟪R ∪ D⟫
  obtainₛ G,rel,read := ⟪z,X ∈ W | z ∈ R ∧ X ∈ D ∧ GhPoolKey(w,R,T,U,V,E,d,A,q,I,H,z,X)⟫ using J
  refine ⟨G,⟨rel.1,?_⟩,?_⟩
  · intro z X X' h h'
    obtain ⟨_,_,_,_,c,t,r,j,a,k,B,cb,s,js,m⟩ := (read z X).mp h
    obtain ⟨_,_,_,_,_,_,_,_,a',k',_,cb',_,js',m'⟩ := (read z X').mp h'
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 a a'
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z basis.reals.1 k k'
    obtain rfl := gh_read_cone_unique Z basis cb cb'
    obtain rfl := unique _ _ _ js js'
    exact gh_pool_read_unique Z m m'
  · intro X xd
    obtain ⟨B,by',r,rr,F,C,v,fn,s,si,sx⟩ := rows X xd
    obtain ⟨c,cr,cb⟩ := gh_read_cone Z basis (cover B A by' ay)
    obtain ⟨j,jr,js⟩ := name s si
    obtain ⟨t,tr,k'⟩ := gh_split_pair Z basis.reals rr jr
    obtain ⟨z,zr,a⟩ := gh_split_pair Z basis.reals cr tr
    exact ⟨z,zr,(read z X).mpr ⟨(law z).mpr (.inl zr),(law X).mpr (.inr xd),
      zr,xd,c,t,r,j,a,k',B,cb,s,js,F,C,v,fn,sx⟩⟩

include real sub seed all th index minimum in
theorem gh_od_measure_pool (ad : AD_d J) (dc : Dc_d J ω) (pt : M.mem P θ) (tab : Fn0_d I C F)
    (rows : ∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
      ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U) :
    ∃ D, Od_d D ∧ (∀ s U, Rd_entry_d s U F → M.mem U D) ∧
      (∀ U, M.mem U D → GhPoolMeasure ω P U ∧ Od_d U) ∧
      ∃ G, M.IsSetFunction J G ∧ ∀ U, M.mem U D → ∃ z, M.mem z R ∧ Rd_entry_d z U G := by
  obtain ⟨b,valid,_⟩ := gh_od_basis Z real
  have eq := valid.reals.1.eq_l Z.1 real.1
  have finite : Fseq_space_d J ω ω b.T := eq ▸ valid.finite
  obtain ⟨α,oa,tag⟩ := gh_degree_exists Z (minimum _ finite) sub
  obtain ⟨Y,yo,ay,_,cover⟩ := gh_degree_class Z real finite oa sub tag
  obtain ⟨q,r,oq,rr,v⟩ := gh_one_real_parameter Z real sub seed (all F)
  obtain ⟨_,V,rank,cv⟩ := ZF.v_cover_l J Z C
  obtainₛ D,d := ⟪U ∈ V | GhPoolMeasure(ω,P,U) ∧ GhPoolRow(R,Y,q,I,U)⟫
  have io := gh_words_od Z real.1 (od_ordinal_l Z (real.1.isOrdinal K)) index
  have od := gh_row_pool Z real.1 (gh_baire_od Z real) (th.1.mem pt) yo oq io (od_rank_layer Z rank) d
  refine ⟨D,od,?_,?_,gh_pool_chart Z valid (eq.symm ▸ index) ay cover
    (q := q) (fun U ud => ((d U).mp ud).2.2)⟩
  · intro s U su
    obtain ⟨si,uc⟩ := tab.bound_l su
    obtain ⟨n,nw,sf⟩ := (index s).mp si
    exact (d U).mpr ⟨v_transitive_l J rank C cv U uc,
      ⟨n,nw,rows s n U nw (fn0_of_function_l K sf) su⟩,A,ay,r,rr,F,C,v,tab,s,si,su⟩
  · intro U ud
    have m := ((d U).mp ud).2.1
    obtain ⟨n,nw,X,xs,u,c⟩ := m
    exact ⟨((d U).mp ud).2.1,gh_kunen_words Z real th pt nw xs ad dc u c⟩

#print axioms gh_pool_chart
#print axioms gh_od_measure_pool
end UltimateL.Intro.RankMarker
