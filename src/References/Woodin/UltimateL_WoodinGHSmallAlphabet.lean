import UltimateL_WoodinGHSmallCharts

/-! Every countable table of quotients admits a common ordinal
alphabet strictly below Θ. Use one partial real coding map for all
prefixes, with no uniformization of the representatives. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded
variable {ω R θ P κ I F C s n U X D p g : M.Domain} (real : Baire_d J ω R)
    (th : Theta J R θ) (pt : M.mem P θ) (wk : M.mem ω κ) (kt : M.mem κ θ)
    (index : Fseq_space_d J ω ω I) (tab : Fn0_d I C F)

include real index in
theorem gh_prefix_chart :
    ∃ H, (∀ r s t, Rd_entry_d (M := M) r s H → Rd_entry_d r t H → s = t) ∧
      ∀ s, M.mem s I → ∃ r, M.mem r R ∧ Rd_entry_d r s H := by
  obtainₛ J₀,id' := ⟪idₛ(ω)⟫ using J
  obtain ⟨E,inj⟩ := ZF.countable_fseq_l J Z real.1 ⟨J₀,id'.1⟩ index
  obtain ⟨d,_,dw⟩ := real.1.1.1
  obtainₛ W,w := ⟪I ∪ R⟫
  obtainₛ H,_rel,h := ⟪r,t ∈ W | r ∈ R ∧ ∃ i, rd_entry0_sat_l(d,i,r) ∧ rd_entry0_sat_l(t,i,E)⟫ using J
  refine ⟨H,?_,?_⟩
  · intro r s t rs rt
    obtain ⟨_,_,rr,i,di,si⟩ := (h r s).mp rs
    obtain ⟨_,_,_,j,dj,tj⟩ := (h r t).mp rt
    obtain rfl := ((real.2 r).mp rr).1.2 _ _ _ di dj
    exact inj.2 s t i si tj
  · intro s si
    obtain ⟨i,iw,ei⟩ := inj.1.2.2 s si
    obtain ⟨r,fr,read⟩ := ZF.exists_constantFunction Z J (source := ω) iw
    have rr := (real.2 r).mpr fr
    exact ⟨r,rr,(h r s).mpr ⟨(w r).mpr (.inr rr),(w s).mpr (.inl si),rr,i,
      (read d i).mpr ⟨dw,rfl⟩,ei⟩⟩

set_predicate GhLabelCode / ghLabelCode_m (ω R P κ F H G x y) in M using Z, Z.1 :=
  ⟪∃ r ∈ R, ∃ z ∈ R, GhSplit(ω,x,r,z) ∧ ∃ s f n U,
    rd_entry0_sat_l(r,s,H) ∧ rd_entry0_sat_l(z,f,G) ∧ Fn0_d(n,ω,s) ∧
    rd_entry0_sat_l(s,U,F) ∧ GhLabel(n,P,κ,U,f,y)⟫

include real th pt wk kt index tab in
theorem gh_small_alphabet (ad : AD_d J) (big : GhAlphabet Z ω P κ F p) :
    ∃ ρ, M.mem ρ θ ∧ GhAlphabet Z ω P κ F ρ := by
  obtain ⟨G,fg,cover⟩ := gh_rep_chart Z real th pt wk kt ad
  obtain ⟨H,fh,name⟩ := gh_prefix_chart Z real index
  obtainₛ W,w := ⟪R ∪ θ⟫
  obtainₛ L,_rel,h := ⟪x,y ∈ W | GhLabelCode(ω,R,P,κ,F,H,G,x,y)⟫ using J
  have unique x i j (xi : Rd_entry_d (M := M) x i L) (xj : Rd_entry_d x j L) : i = j := by
    obtain ⟨_,_,r,_,z,_,a,s,f,m,U,rs,zf,mf,su,fi⟩ := (h x i).mp xi
    obtain ⟨_,_,r',_,z',_,b,t,g,l,V,rt,zg,lf,tv,gj⟩ := (h x j).mp xj
    obtain ⟨rfl,rfl⟩ := gh_split_eq Z real.1 a b
    obtain rfl := fh _ _ _ rs rt
    obtain rfl := fg.2 _ _ _ zf zg
    obtain rfl := Structure.IsDomainOf.eq Z.1 (fn0_function_l K mf).2.1 (fn0_function_l K lf).2.1
    obtain rfl := (fn0_function_l K tab).1.2 _ _ _ su tv
    obtain ⟨B,T,δ,q,ds,spec,qr⟩ := fi
    have chart := (rq_ordinal_spec_l Z).mp spec
    exact chart.function.1.2 _ _ _ qr ((gh_label_read Z ds chart).mp gj)
  have miss : ∃ i, M.mem i θ ∧ ¬ ∃ x, M.mem x R ∧ Rd_entry_d x i L :=
    Classical.byContradiction fun no => gh_no_real_hit Z th
      (fun i it => Classical.byContradiction fun bad => no ⟨i,it,bad⟩) unique
  obtain ⟨l,lt,bad⟩ := miss
  refine ⟨l,lt,fun t m V mw tf tv => ?_⟩
  obtain ⟨B,T,δ,q,ds,chart,_⟩ := big t m V mw tf tv
  refine ⟨B,T,δ,q,ds,chart,?_⟩
  have no : ¬ M.mem l δ := by
    intro ld
    obtain ⟨f,ft,fl⟩ := chart.onto l ld
    obtain ⟨z,zr,zf⟩ := cover m B f mw ds (fn0_of_function_l K ((chart.space f).mp ft))
    obtain ⟨r,rr,rt⟩ := name t ((index t).mpr ⟨m,mw,fn0_function_l K tf⟩)
    obtain ⟨x,xr,split⟩ := gh_split_pair Z real rr zr
    exact bad ⟨x,xr,(h x l).mpr ⟨(w x).mpr (.inl xr),(w l).mpr (.inr lt),r,rr,z,zr,split,
      t,f,m,V,rt,zf,tf,tv,(gh_label_read Z ds chart).mpr fl⟩⟩
  rcases KP.ordinal_trichotomy_l K chart.ordinal (th.1.mem lt) with eq|dl|ld
  · exact eq ▸ fun _ h => h
  · exact (th.1.mem lt).transitive.memberSubset dl
  · exact (no ld).elim

#print axioms gh_prefix_chart
#print axioms gh_small_alphabet
end UltimateL.Intro.RankMarker
