import UltimateL_WoodinGHPoolOrder

/-! A single bound below Θ for every quotient label used by every
table from a real-indexed pool. Only finite words need to be read. -/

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

variable {D G κ : M.Domain}

set_predicate GhPoolLabel / ghPoolLabel_m (w R P κ d D G H x i) in M using Z, Z.1 :=
  ⟪∃ z r t c, GhSplit(w,x,z,r) ∧ GhSplit(w,r,t,c) ∧ ∃ n ∈ w, t ∈ R ∧
    rd_entry0_sat_l(d,n,t) ∧ ∃ U ∈ D, rd_entry0_sat_l(z,U,G) ∧
      ∃ f, rd_entry0_sat_l(c,f,H) ∧ GhLabel(n,P,κ,U,f,i)⟫

include real th in
theorem gh_pool_alphabet (ad : AD_d J) (dc : Dc_d J ω)
    (pt : M.mem P θ) (wk : M.mem ω κ) (kt : M.mem κ θ) (gf : M.IsSetFunction J G)
    (onto : ∀ U, M.mem U D → ∃ z, M.mem z R ∧ Rd_entry_d z U G) :
    ∃ p, M.mem p θ ∧ ∀ F, (∀ s U, Rd_entry_d s U F → M.mem U D) →
      (∀ s n U, M.mem n ω → Fn0_d n ω s → Rd_entry_d s U F →
        ∃ X, Rq_words_d n P X ∧ Maximal_d (ℳ := M) X U ∧ Cc_d ω X U) →
      GhAlphabet Z ω P κ F p := by
  obtain ⟨d,_,dw⟩ := real.1.1.1
  obtain ⟨H,hf,rep⟩ := gh_rep_chart Z real th pt wk kt ad
  obtainₛ W,w := ⟪R ∪ θ⟫
  obtainₛ B,_rel,read := ⟪x,i ∈ W | GhPoolLabel(ω,R,P,κ,d,D,G,H,x,i)⟫ using J
  have unique x i j (xi : Rd_entry_d x i B) (xj : Rd_entry_d x j B) : i = j := by
    obtain ⟨_,_,_,_,t,_,a,b,_,_,tr,dn,_,_,zu,_,cf,fi⟩ := (read x i).mp xi
    obtain ⟨_,_,_,_,_,_,a',b',_,_,_,dm,_,_,zv,_,ch,hj⟩ := (read x j).mp xj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 a a'
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 b b'
    obtain rfl := ((real.2 t).mp tr).1.2 _ _ _ dn dm
    obtain rfl := gf.2 _ _ _ zu zv
    obtain rfl := hf.2 _ _ _ cf ch
    obtain ⟨_,_,_,_,ds,spec,qi⟩ := fi
    have chart := (rq_ordinal_spec_l Z).mp spec
    exact chart.function.1.2 _ _ _ qi ((gh_label_read Z ds chart).mp hj)
  have miss : ∃ p, M.mem p θ ∧ ¬ ∃ x, M.mem x R ∧ Rd_entry_d x p B :=
    Classical.byContradiction fun no => gh_no_real_hit Z th
      (fun i it => Classical.byContradiction fun bad => no ⟨i,it,bad⟩) unique
  obtain ⟨p,small,absent⟩ := miss
  refine ⟨p,small,fun F pool rows s n U nw sf su => ?_⟩
  obtain ⟨X,ds,ultra,cc⟩ := rows s n U nw sf su
  obtain ⟨T,δ,q,chart⟩ := rq_ordinal_quotient_l Z real.1 dc (th.1.mem kt) ⟨ω,wk⟩ ultra cc
  refine ⟨X,T,δ,q,ds,chart,?_⟩
  rcases KP.ordinal_trichotomy_l K chart.ordinal (th.1.mem small) with eq|lt|gt
  · exact eq ▸ fun _ h => h
  · exact (th.1.mem small).transitive.memberSubset lt
  · obtain ⟨f,ft,fp⟩ := chart.onto p gt
    obtain ⟨c,cr,cf⟩ := rep n X f nw ds (fn0_of_function_l K ((chart.space f).mp ft))
    obtain ⟨t,tf,law⟩ := ZF.exists_constantFunction Z J (source := ω) nw
    have tr := (real.2 t).mpr tf
    obtain ⟨z,zr,zu⟩ := onto U (pool s U su)
    obtain ⟨r,rr,b⟩ := gh_split_pair Z real tr cr
    obtain ⟨x,xr,a⟩ := gh_split_pair Z real zr rr
    exact (absent ⟨x,xr,(read x p).mpr ⟨(w x).mpr (.inl xr),(w p).mpr (.inr small),
      z,r,t,c,a,b,n,nw,tr,(law d n).mpr ⟨dw,rfl⟩,U,pool s U su,zu,f,cf,
      (gh_label_read Z ds chart).mpr fp⟩⟩).elim

#print axioms gh_pool_alphabet
end UltimateL.Intro.RankMarker
