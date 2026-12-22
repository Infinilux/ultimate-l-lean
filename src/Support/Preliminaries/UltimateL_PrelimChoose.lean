import UltimateL_PrelimConstruct
import YesMetaZFC.SetTheory.Card.Properties.SuccessorRegularity
import YesMetaZFC.Model.SetTheory.Reflection.ZfcTransfer

/-! # Existence of the cuts and side forcings in real ZFC models
The plain construction needs no second inaccessible. For an application
of the local ZFC-based forcing theorem, the proper-class Woodin variant
provides the stronger cut while preserving any supplied lower level.
Neither variant silently infers reflection of an unbounded formula.
-/
namespace UltimateL.Prelim
open YesMetaZFC.SetTheory
open YesMetaZFC.SetTheory.Definitional.Project
open YesMetaZFC.SetTheory.InnerModel
open YesMetaZFC.SetTheory.LargeCardinal
open YesMetaZFC.SetTheory.Internal

universe u
variable {M : Structure.{u}} (z : M.Models ZFC)
local notation "Z" => ZFC.models_zf_l z
local notation "K" => ZF.modelsKP (ZFC.models_zf_l z)
local notation "J" => kp_pair_l (ZF.modelsKP (ZFC.models_zf_l z))
variable {ω κ δ μ μ₁ μ₂ η θ V P R p f A B : M.Domain} {k : Kind}

/-- Choose an ordinary cardinal cut containing the supplied objects. This
does not assert that the cut has any reflection property. -/
theorem lower_cut (ord : M.IsOrdinal δ) (κ f : M.Domain) :
    ∃ μ B, M.mem δ μ ∧ M.IsCardinal J μ ∧ V_d J μ B ∧ M.mem κ B ∧ M.mem f B := by
  obtain ⟨t,ht⟩ := KP.exists_pair K κ f
  obtain ⟨s,hs⟩ := KP.exists_pair K δ t
  obtain ⟨α,X,rank,inside⟩ := ZF.v_cover_l J Z s
  have tr := v_transitive_l J rank
  have da := ZF.v_ordinal_height_l Z rank ord (tr _ inside _ ((hs δ).mpr (.inl rfl)))
  have tx := tr _ inside _ ((hs t).mpr (.inr rfl))
  obtain ⟨μ,hμ,_⟩ := ZF.cardinalSuccessor_existsUnique Z J (v_ordinal_l J rank)
  obtain ⟨B,hB⟩ := ZF.v_exists_l J Z hμ.1.1
  have sb := (v_transitive_l J hB).memberSubset (ZF.v_mem_l J Z rank hB hμ.2.1)
  exact ⟨μ,B,hμ.1.1.transitive α hμ.2.1 _ da,hμ.1,hB,
    sb _ (tr _ tx _ ((ht κ).mpr (.inl rfl))),sb _ (tr _ tx _ ((ht f).mpr (.inr rfl)))⟩

theorem lower_algebra_cut (hw : M.IsOmega ω) (base : V_d J μ B) :
    ∃ μ₁ μ₂ η A, M.IsCardinalSuccessor J μ₁ μ ∧ M.IsCardinalSuccessor J μ₂ μ₁ ∧
      M.IsOrdinalAddition J η μ₂ ω ∧ V_d J η A ∧ M.mem μ η ∧ Sub M B A := by
  obtain ⟨μ₁,s₁,_⟩ := ZF.cardinalSuccessor_existsUnique Z J (v_ordinal_l J base)
  obtain ⟨μ₂,s₂,_⟩ := ZF.cardinalSuccessor_existsUnique Z J s₁.1.1
  obtain ⟨η,sum,_⟩ := ZF.ordinalAddition_existsUnique Z J μ₂ (hw.isOrdinal K)
  obtain ⟨two,lim⟩ := add_omega_limit J Z hw s₂.1.1 sum
  obtain ⟨A,a⟩ := ZF.v_exists_l J Z lim.1
  have lt := lim.1.transitive _ two μ (s₂.1.1.transitive _ s₂.2.1 _ s₁.2.1)
  exact ⟨μ₁,μ₂,η,A,s₁,s₂,sum,a,lt,
    (v_transitive_l J a).memberSubset (ZF.v_mem_l J Z base a lt)⟩

theorem regular_above (hw : M.IsOmega ω) (ord : M.IsOrdinal η) (lt : M.mem ω η) :
    ∃ θ, M.mem η θ ∧ M.IsRegularCardinal J θ := by
  obtain ⟨ν,s,_⟩ := ZF.cardinalSuccessor_existsUnique Z J ord
  obtain ⟨θ,t,_⟩ := ZF.cardinalSuccessor_existsUnique Z J s.1.1
  have wn := s.1.1.transitive _ s.2.1 _ lt
  exact ⟨θ,t.1.1.transitive _ t.2.1 _ s.2.1,
    ZFC.cardinal_succ_regular_l J z hw
      ⟨s.1,ZF.exists_inclusionInjection Z J (s.1.1.transitive _ wn)⟩ t⟩

/-- No extra inaccessible is needed to form both actual named algebras
and side forcings. This is an existence statement for Notation 2.3, not
a claim of the Σ₂-correctness used elsewhere in the argument. -/
theorem realize (sc : Intro.SupercompactAt J δ) (tower : Tower J k ω δ V P R)
    (cond : M.mem p P) (κ f : M.Domain) :
    ∃ μ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨μ,B,dm,_,base,ki,fi⟩ := lower_cut z tower.limit.1 κ f
  obtain ⟨μ₁,μ₂,η,A,s₁,s₂,sum,low,lt,sub⟩ := lower_algebra_cut z tower.omega base
  obtain ⟨ω',hw',_,wd'⟩ := sc.1
  have wd : M.mem ω δ := hw'.eq_l z.1 tower.omega ▸ wd'
  have ηo := v_ordinal_l J low
  obtain ⟨θ,ηθ,reg⟩ := regular_above z tower.omega ηo
    (ηo.transitive _ (ηo.transitive _ lt _ dm) _ wd)
  obtain ⟨a,spec,_,_,_,_,rest⟩ := realize_at z sc tower cond dm s₁ s₂ sum low
    (sub _ ki) (sub _ fi) ηθ reg
  exact ⟨μ,θ,a,spec,rest⟩

/-- Under the proper-class Woodin hypothesis, choose an inaccessible
above any specified ordinal. -/
theorem woodin_cut (woods : M.SatisfiesSentence Axioms.woodin_proper)
    (hw : M.IsOmega ω) (ord : M.IsOrdinal η) :
    ∃ θ, M.mem η θ ∧ M.mem ω θ ∧ M.IsRegularCardinal J θ ∧
      M.IsStrongLimitCardinal J θ := by
  obtain ⟨Δ,lt,wd⟩ := ((wd_proper_axiom_sat_l J z.1).mp woods) η ord
  obtain ⟨θ,hθ,_,above,reg,strong⟩ := woodin_inaccessible_above_l J z hw wd lt
  exact ⟨θ,hθ,above,reg,strong⟩

variable {a : Parameters M}

theorem Parameters.RankData.middle_zfc (d : a.RankData J)
    (reg : M.IsRegularCardinal J a.theta)
    (strong : M.IsStrongLimitCardinal J a.theta)
    (ne : Nonempty {x // M.mem x a.thetaRank}) :
    (rt_model_l a.thetaRank ne).Models ZFC := by
  have above := d.thetaRegular.isCardinal.1.transitive _ d.thetaAbove _
    ((v_ordinal_l J d.lowRank).transitive _ (d.delta_low Z) _ d.above)
  obtain ⟨_,_,mem,model⟩ := zc_inaccessible_l z d.towerData.omega above
    reg strong d.middleRank
  exact model.membership_l J Z d.towerData.omega mem ne


/-- Successor cardinals stay below a strong limit. The argument also
works for a non-cardinal ordinal predecessor, by Cantor's theorem. -/
theorem successor_below (strong : M.IsStrongLimitCardinal J θ)
    (lt : M.mem μ θ) (sc : M.IsCardinalSuccessor J μ₁ μ) : M.mem μ₁ θ := by
  obtain ⟨D,pow,cantor⟩ := ZF.exists_powerSet_cardinalLess Z J μ
  obtain ⟨ν,card,equiv⟩ := ZFC.cardinal_rep_l J z D
  have small := strong.2 _ lt D pow
  have mu := strong.1.1.mem lt
  have high : M.mem μ ν := by
    have no (sub : M.MemberSubset ν μ) : False := by
      obtain ⟨f,bij⟩ := equiv.symm Z J
      exact cantor.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J cantor.1
        ⟨f,bij.1.1.mono_target_l J sub,bij.1.2⟩)
    rcases KP.ordinal_trichotomy_l K mu card.1 with rfl | h | h
    · exact (no (fun _ hx => hx)).elim
    · exact h
    · exact (no (mu.transitive ν h)).elim
  have low : M.mem ν θ := by
    have no (sub : M.MemberSubset θ ν) : False := by
      obtain ⟨f,bij⟩ := equiv
      obtain ⟨g,rest⟩ := ZF.exists_restriction Z J f θ
      exact small.2 (ZF.equinumerous_of_cardinalLessOrEqual Z J small.1
        ⟨g,rest.isSetFunctionFromTo bij.1.1 sub,
          fun x y t a b => bij.1.2 x y t ((rest.2 x t).mp a).2 ((rest.2 y t).mp b).2⟩)
    rcases KP.ordinal_trichotomy_l K card.1 strong.1.1 with rfl | h | h
    · exact (no (fun _ hx => hx)).elim
    · exact h
    · exact (no (card.1.transitive θ h)).elim
  rcases sc.2.2 ν card high with rfl | h
  · exact low
  · exact strong.1.1.transitive ν low μ₁ h

theorem low_below (strong : M.IsStrongLimitCardinal J θ) (hw : M.IsOmega ω)
    (above : M.mem ω θ) (lt : M.mem μ θ)
    (s₁ : M.IsCardinalSuccessor J μ₁ μ) (s₂ : M.IsCardinalSuccessor J μ₂ μ₁)
    (sum : M.IsOrdinalAddition J η μ₂ ω) : M.mem η θ :=
  sum_below Z strong.1 hw above
    (successor_below z strong (successor_below z strong lt s₁) s₂) above sum

/-- Preserve the lower parameters at any sufficiently tall window of
cofinality at least δ. Neither regularity nor a strong limit at Θ is needed. -/
theorem realize_at_window (sc : Intro.SupercompactAt J δ)
    (tower : Tower J k ω δ V P R) (cond : M.mem p P) (dm : M.mem δ μ)
    (base : V_d J μ B) (ki : M.mem κ B) (fi : M.mem f B)
    (window : WindowCard J δ θ)
    (bound : ∀ μ₁ μ₂ η, M.IsCardinalSuccessor J μ₁ μ → M.IsCardinalSuccessor J μ₂ μ₁ →
      M.IsOrdinalAddition J η μ₂ ω → M.mem η θ) :
    ∃ a : Parameters M, a.ForInput k ω κ δ μ θ V P R p f ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨μ₁,μ₂,η,A,s₁,s₂,sum,low,_,sub⟩ := lower_algebra_cut z tower.omega base
  obtain ⟨a,spec,_,_,_,_,rest⟩ := realize_at_cofinal z sc tower cond dm s₁ s₂ sum low
    (sub _ ki) (sub _ fi) (bound _ _ _ s₁ s₂ sum) window
  exact ⟨a,spec,rest⟩

/-- The reflected theory of V_Θ is supplied separately: large cofinality
alone is *not* a reflection principle. -/
theorem realize_at_window_zfc {E : M.Domain} (sc : Intro.SupercompactAt J δ)
    (tower : Tower J k ω δ V P R) (cond : M.mem p P) (dm : M.mem δ μ)
    (base : V_d J μ B) (ki : M.mem κ B) (fi : M.mem f B)
    (window : WindowCard J δ θ)
    (bound : ∀ μ₁ μ₂ η, M.IsCardinalSuccessor J μ₁ μ → M.IsCardinalSuccessor J μ₂ μ₁ →
      M.IsOrdinalAddition J η μ₂ ω → M.mem η θ)
    (rank : V_d J θ E) (model : ∀ ne, (rt_model_l E ne).Models ZFC) :
    ∃ a : Parameters M, a.ForInput k ω κ δ μ θ V P R p f ∧
      (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨a,spec,L,C,O,H,D,T,r⟩ := realize_at_window z sc tower cond dm base ki fi window bound
  refine ⟨a,spec,?_,L,C,O,H,D,T,r⟩
  have eq : a.thetaRank = E := ZF.v_unique_l J Z (spec.theta ▸ r.middleRank) rank
  rw [eq]
  exact model

/-- Preserve *both* prescribed cut ordinals. The inequality
μ⁺⁺ + ω < θ follows from the assumptions, rather than being stipulated. -/
theorem realize_at_inaccessible (sc : Intro.SupercompactAt J δ)
    (tower : Tower J k ω δ V P R) (cond : M.mem p P) (dm : M.mem δ μ)
    (base : V_d J μ B) (ki : M.mem κ B) (fi : M.mem f B)
    (lt : M.mem μ θ) (reg : M.IsRegularCardinal J θ) (strong : M.IsStrongLimitCardinal J θ) :
    ∃ a : Parameters M, a.ForInput k ω κ δ μ θ V P R p f ∧
      M.IsStrongLimitCardinal J a.theta ∧
      (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨μ₁,μ₂,η,A,s₁,s₂,sum,low,_,sub⟩ := lower_algebra_cut z tower.omega base
  obtain ⟨ω',hw',_,wd'⟩ := sc.1
  have wd : M.mem ω δ := hw'.eq_l z.1 tower.omega ▸ wd'
  have above := strong.1.1.transitive _ (strong.1.1.transitive _ lt _ dm) _ wd
  have bound := low_below z strong tower.omega above lt s₁ s₂ sum
  obtain ⟨a,spec,_,_,_,_,L,C,O,H,D,T,r⟩ := realize_at z sc tower cond dm s₁ s₂ sum low
    (sub _ ki) (sub _ fi) bound reg
  have atθ : M.IsStrongLimitCardinal J a.theta := spec.theta.symm ▸ strong
  exact ⟨a,spec,atθ,r.toRankData.middle_zfc z (spec.theta.symm ▸ reg) atθ,L,C,O,H,D,T,r⟩

/-- Preserve the caller's reflected cut μ, tower, condition and
representative. With proper-class Woodins the chosen regular upper
cut can also provide the actual ZFC universe used by the local argument. -/
theorem realize_for_woodins (woods : M.SatisfiesSentence Axioms.woodin_proper)
    (sc : Intro.SupercompactAt J δ) (tower : Tower J k ω δ V P R)
    (cond : M.mem p P) (dm : M.mem δ μ)
    (base : V_d J μ B) (ki : M.mem κ B) (fi : M.mem f B) :
    ∃ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
      M.IsStrongLimitCardinal J a.theta ∧
      (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
      ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨θ,lt,_,reg,strong⟩ := woodin_cut z woods tower.omega (v_ordinal_l J base)
  exact ⟨θ,realize_at_inaccessible z sc tower cond dm base ki fi lt reg strong⟩


/-- Sentence-level specialization. Both kinds of towers use the same
supercompact and every chosen p and f can be carried along. -/
theorem side_forcings_of_sentences
    (super : M.SatisfiesSentence Intro.supercompactSentence)
    (woods : M.SatisfiesSentence Axioms.woodin_proper) :
    ∃ δ ω V, Intro.SupercompactAt J δ ∧ M.IsOmega ω ∧ V_d J δ V ∧
      ∀ k, ∃ P R, Tower J k ω δ V P R ∧
        ∀ p, M.mem p P → ∀ κ f, ∃ μ θ a, Parameters.ForInput a k ω κ δ μ θ V P R p f ∧
          M.IsStrongLimitCardinal J a.theta ∧
          (∀ ne, (rt_model_l a.thetaRank ne).Models ZFC) ∧
          ∃ L C O H D T, a.Realized J L C O H D T := by
  obtain ⟨δ,sc⟩ := (Intro.satisfies_supercompact z).mp super
  obtain ⟨ω,V,hw,_,rank,towers⟩ := supercompact_towers z sc
  refine ⟨δ,ω,V,sc,hw,rank,?_⟩
  intro k
  obtain ⟨P,R,h⟩ := towers k
  refine ⟨P,R,h,?_⟩
  intro p hp κ f
  obtain ⟨μ,B,dm,_,base,ki,fi⟩ := lower_cut z h.limit.1 κ f
  exact ⟨μ,realize_for_woodins z woods sc h hp dm base ki fi⟩

end UltimateL.Prelim
