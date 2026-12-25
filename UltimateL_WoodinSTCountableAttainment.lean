import UltimateL_WoodinSTTaggedWidth
import UltimateL_WoodinSTWidthAboveOmega

/-! Attainment at countable cofinality. If the supremum is not
attained, the internal countable choice argument bounds *every*
ω-sequence below it. The proof uses exact least alphabets, not a
cofinality bound imported from the outside. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Intro UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K


variable {w R θ δ ν κ ℓ f : M.Domain}

/-- A missing top forces every genuinely Suslin set to be SCS. This
uses the asymmetric-set theorem only in its valid direction. -/
theorem gh_st_presented_of_unattained (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (no : ¬ GhSTWidth Z w R δ) : ∀ E, GhSTSuslin Z w R E → GhPresented Z w R θ E := by
  rintro E ⟨er,p,op,t⟩
  refine (gh_martin_two_suslin Z real ad dc th ?_).1
  apply Classical.byContradiction
  intro miss
  obtain ⟨κ,_,inf,⟨Y,yr,tree,min⟩,all⟩ := gh_st_largest_of_asymmetric Z real ad dc th er op t miss
  have width : GhSTWidth Z w R κ := ⟨inf.1.1,Y,yr,tree,min⟩
  rcases KP.ordinal_trichotomy_l K inf.1.1 sup.card.1 with eq|lt|gt
  · exact no (eq ▸ width)
  · obtain ⟨A,⟨ar,i,oi,ta⟩,bad⟩ := sup.sharp κ lt
    exact bad (all i oi A ar ta)
  exact KP.mem_irrefl_d K δ ((sup.sup δ).mpr ⟨κ,width,gt⟩)

/-- The nonattained case is a genuine limit of distinct realized
Suslin widths, not merely a limit of arbitrary ordinal labels. -/
theorem gh_st_unattained_limit (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (no : ¬ GhSTWidth Z w R δ) :
    M.IsLimitOrdinal δ ∧ ∀ a, M.mem a δ → ∃ κ, M.mem a κ ∧ M.mem κ δ ∧ GhSTWidth Z w R κ := by
  have more a (ha : M.mem a δ) : ∃ κ, M.mem a κ ∧ M.mem κ δ ∧ GhSTWidth Z w R κ := by
    obtain ⟨κ,width,ak⟩ := (sup.sup a).mp ha
    refine ⟨κ,ak,?_,width⟩
    rcases KP.ordinal_trichotomy_l K width.1 sup.card.1 with eq|lt|gt
    · exact (no (eq ▸ width)).elim
    · exact lt
    exact (KP.mem_irrefl_d K δ ((sup.sup δ).mpr ⟨κ,width,gt⟩)).elim
  refine ⟨⟨sup.card.1,⟨w,gh_st_width_above_omega Z real ad dc th sup⟩,?_⟩,more⟩
  intro a ha
  obtain ⟨κ,ak,kd,_⟩ := more a ha
  exact ⟨κ,kd,ak⟩

/-- For any internal f : ℓ → δ, ℓ ⊆ ω, choose Aₙ not representable
at f(n), then use the strictly smaller width of the *tagged* join.
The common enlarged alphabet ν remains < δ and works for all Aₙ. -/
theorem gh_st_unattained_sequence_bound (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (no : ¬ GhSTWidth Z w R δ) (short : M.MemberSubset ℓ w)
    (seq : M.IsSetFunctionFromTo J f ℓ δ) :
    ∃ ν, M.mem ν δ ∧ ∀ n a, Rd_entry_d n a f → M.mem a ν := by
  have wd := gh_st_width_above_omega Z real ad dc th sup
  obtainₛ P,pow := ⟪𝒫(R)⟫
  obtainₛ V,un := ⟪w ∪ P⟫
  obtainₛ W,_rel,read := ⟪n,A ∈ V | GhSTSuslin(w,R,A) ∧
    ∀ a, rd_entry0_sat_l(n,a,f) → ¬ GhParameterProjection(w,a,A)⟫ using J
  have total n (nw : M.mem n w) : ∃ A, M.mem A P ∧ Rd_entry_d n A W := by
    by_cases hl : M.mem n ℓ
    · obtain ⟨a,ha,na⟩ := seq.2.2 n hl
      obtain ⟨A,s,bad⟩ := sup.sharp a ha
      have ap := (pow A).mpr s.1
      refine ⟨A,ap,(read n A).mpr ⟨(un n).mpr (.inl nw),(un A).mpr (.inr ap),s,?_⟩⟩
      intro b nb
      obtain rfl := seq.1.2 n a b na nb
      exact bad
    obtain ⟨A,s,_⟩ := sup.sharp w wd
    have ap := (pow A).mpr s.1
    exact ⟨A,ap,(read n A).mpr ⟨(un n).mpr (.inl nw),(un A).mpr (.inr ap),s,
      fun _ nb => (hl (seq.input_mem_of_pairMember nb)).elim⟩⟩
  obtain ⟨F,fn,choose⟩ := dc_uniformize_l Z real.1 dc total
  have each n A (na : Rd_entry_d n A F) : M.MemberSubset A R ∧ GhPresented Z w R θ A := by
    have s := ((read n A).mp (choose n A na)).2.2.1
    exact ⟨s.1,gh_st_presented_of_unattained Z real ad dc th sup no A s⟩
  obtain ⟨B,pr,red⟩ := gh_st_tagged_width Z real ad dc th fn each
  obtain ⟨br,_,q,_,_,oq,qt,_⟩ := gh_two_suslin_of_presented Z real ad dc th pr
  obtain ⟨p,_,card,t,min⟩ := gh_st_least_width Z real th oq qt
  have pd : M.mem p δ := by
    have width : GhSTWidth Z w R p := ⟨card.1,B,br,t,min⟩
    rcases KP.ordinal_trichotomy_l K card.1 sup.card.1 with eq|lt|gt
    · exact (no (eq ▸ width)).elim
    · exact lt
    exact (KP.mem_irrefl_d K δ ((sup.sup δ).mpr ⟨p,width,gt⟩)).elim
  obtain ⟨ν,vd,inf,pv,_⟩ := ZF.common_cardinal_l J Z sup.card.1 wd pd wd
  have tree := gh_projection_alphabet_injection Z real.1 pv t
  refine ⟨ν,vd,?_⟩
  intro n a na
  obtain ⟨A,_,nA⟩ := fn.2.1 n (short n (seq.input_mem_of_pairMember na))
  have bad := ((read n A).mp (choose n A nA)).2.2.2 a na
  have small := gh_st_same_alphabet Z real inf (each n A nA).1 (red n A nA) tree
  have oa := sup.card.1.mem (seq.output_mem_of_pairMember na)
  rcases KP.ordinal_trichotomy_l K oa inf.1.1 with eq|lt|gt
  · subst a
    exact (bad small).elim
  · exact lt
  exact (bad (gh_projection_alphabet_injection Z real.1
    (ZF.exists_inclusionInjection Z J (oa.transitive.memberSubset gt)) small)).elim

theorem gh_st_attained_of_short_cofinal (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (short : M.MemberSubset ℓ w) (cof : M.HasCofinalOrdinalSequence J ℓ δ) :
    GhSTWidth Z w R δ := by
  apply Classical.byContradiction
  intro no
  obtain ⟨f,cf⟩ := cof
  obtain ⟨ν,vd,bd⟩ := gh_st_unattained_sequence_bound Z real ad dc th sup no short cf.isSetFunctionFromTo
  obtain ⟨D,rng,s⟩ := cf.2.2.1.2.2
  obtain ⟨a,ar,va⟩ := (s ν).mp vd
  obtain ⟨n,na⟩ := (rng a).mp ar
  exact KP.mem_irrefl_d K ν ((sup.card.1.mem vd).transitive a (bd n a na) ν va)

theorem gh_st_unattained_cofinality (real : Baire_d J w R) (ad : AD_d J)
    (dc : Dc_d J w) (th : Theta J R θ) (sup : GhSTWidthSup Z w R θ δ)
    (no : ¬ GhSTWidth Z w R δ) (cf : M.IsCofinality J ν δ) : M.mem w ν := by
  have less (nw : M.MemberSubset ν w) :=
    no (gh_st_attained_of_short_cofinal Z real ad dc th sup nw cf.2.1)
  rcases KP.ordinal_trichotomy_l K cf.1.1 (real.1.isOrdinal K) with eq|lt|gt
  · exact (less (eq ▸ fun _ => id)).elim
  · exact (less ((real.1.isOrdinal K).transitive.memberSubset lt)).elim
  exact gt

#print axioms gh_st_presented_of_unattained
#print axioms gh_st_unattained_limit
#print axioms gh_st_unattained_sequence_bound
#print axioms gh_st_attained_of_short_cofinal
#print axioms gh_st_unattained_cofinality
end UltimateL.Intro.RankMarker
