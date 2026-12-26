import ColumnReadyOrdinalPower
import ColumnReadyPrefixBelow
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 1800000

set_predicate VpCollBefore / vp_coll_before_m (r a x) in M satisfies vp_coll_before_read :=
  ⟪∃j∈a,rd_entry0_sat_l(x,j,r)⟫
theorem vp_coll_before_delta {n} (r a x : Term n) :
    (vp_coll_before_m r a x).IsDelta0 := .existsMem _ (rd_entry0_delta_l ..)

set_predicate VpCollPrefix / vp_coll_prefix_m (D E r a W F) in M satisfies vp_coll_prefix_read :=
  ⟪(∀p∈F,∃x∈D,∃u∈W,kpair0_sat_l(p,x,u)) ∧
   (∀x∈D,VpCollBefore(r,a,x)↔∃u∈W,rd_entry0_sat_l(x,u,F)) ∧
   (∀x∈D,∀u∈W,rd_entry0_sat_l(x,u,F) →
     (∀v∈u,∃y∈D,rd_entry0_sat_l(y,x,E)∧rd_entry0_sat_l(y,v,F))∧
     (∀y∈D,rd_entry0_sat_l(y,x,E)→∃v∈u,rd_entry0_sat_l(y,v,F)))⟫
theorem vp_coll_prefix_delta {n} (D E r a W F : Term n) :
    (vp_coll_prefix_m D E r a W F).IsDelta0 :=
  .conj (.forallMem _ (.existsMem _ (.existsMem _ (kpair0_delta_l ..))))
    (.conj (.forallMem _ (.iff (vp_coll_before_delta ..) (.existsMem _ (rd_entry0_delta_l ..))))
      (.forallMem _ (.forallMem _ (.imp (rd_entry0_delta_l ..)
        (.conj (.forallMem _ (.existsMem _ (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..))))
          (.forallMem _ (.imp (rd_entry0_delta_l ..) (.existsMem _ (rd_entry0_delta_l ..)))))))))

theorem vp_coll_prefix_exact {D E r l a W F h X : M.Domain}
    (ord : M.IsOrdinal l) (rf : M.IsSetFunctionFromTo I r D l)
    (hf : M.IsSetFunctionFromTo I h D X)
    (down : ∀x y i j,Rd_entry_d x i r→Rd_entry_d y j r→Rd_entry_d y x E→M.mem j i)
    (collapse : ∀x u,Rd_entry_d x u h→∀v,M.mem v u↔∃y,M.mem y D∧Rd_entry_d y x E∧Rd_entry_d y v h)
    (pref : VpCollPrefix D E r a W F) :
    ∀x u,Rd_entry_d x u F↔VpCollBefore r a x∧Rd_entry_d x u h := by
  have typed x u (xu : Rd_entry_d x u F) : M.mem x D ∧ M.mem u W := by
    obtain ⟨p,pair,pf⟩ := xu
    obtain ⟨y,yd,v,vw,pair'⟩ := pref.1 p pf
    obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pair'
    exact ⟨yd,vw⟩
  have core : ∀j,M.mem j l → ∀x,M.mem x D→∀u,M.mem u W→Rd_entry_d x j r→Rd_entry_d x u F→Rd_entry_d x u h := by
    intro j₀ jl₀
    apply (ord.mem jl₀).inductionWithin (fun j=>∀x,M.mem x D→∀u,M.mem u W→Rd_entry_d x j r→Rd_entry_d x u F→Rd_entry_d x u h)
    · obtainₛ B,law := ⟪j∈j₀ | ¬ (∀x∈D,∀u∈W,rd_entry0_sat_l(x,j,r)→rd_entry0_sat_l(x,u,F)→rd_entry0_sat_l(x,u,h))⟫
      exact ⟨B,law⟩
    · intro j jo le ih x xd u uw xj xu
      obtain ⟨v,vX,xv⟩ := hf.2.2 x xd
      have e : u=v := Z.1.eq_of_same_members u v fun t=>by
        constructor
        · intro tu
          obtain ⟨y,yd,yx,yt⟩ := (pref.2.2 x xd u uw xu).1 t tu
          obtain ⟨i,il,yi⟩ := rf.2.2 y yd
          exact (collapse x v xv t).mpr ⟨y,yd,yx,ih i (down x y j i xj yi yx) y yd t (typed y t yt).2 yi yt⟩
        · intro tv
          obtain ⟨y,yd,yx,yt⟩ := (collapse x v xv t).mp tv
          obtain ⟨s,su,ys⟩ := (pref.2.2 x xd u uw xu).2 y yd yx
          obtain ⟨i,il,yi⟩ := rf.2.2 y yd
          have yh := ih i (down x y j i xj yi yx) y yd s (typed y s ys).2 yi ys
          exact (hf.1.2 _ _ _ yh yt) ▸ su
      exact e.symm ▸ xv
  have eq j (jl : M.mem j l) x u (xd : M.mem x D) (xj : Rd_entry_d x j r) (xu : Rd_entry_d x u F) := 
    core j jl x xd u (typed x u xu).2 xj xu
  intro x u
  constructor
  · intro xu
    obtain ⟨xd,uw⟩ := typed x u xu
    obtain ⟨j,jl,xj⟩ := rf.2.2 x xd
    exact ⟨(pref.2.1 x xd).mpr ⟨u,uw,xu⟩,eq j jl x u xd xj xu⟩
  · rintro ⟨before,xu⟩
    have xd := hf.input_mem_of_pairMember xu
    obtain ⟨v,vw,xv⟩ := (pref.2.1 x xd).mp before
    obtain ⟨j,jl,xj⟩ := rf.2.2 x xd
    exact (hf.1.2 _ _ _ (eq j jl x v xd xj xv) xu) ▸ xv

#print axioms vp_coll_prefix_exact
end UltimateL.RouteCol

