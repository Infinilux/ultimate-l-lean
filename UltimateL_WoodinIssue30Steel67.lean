import UltimateL_WoodinIssue30CaptureRestrict
/-!
# Steel 6.7: stationarily many countable captured elementary substructures

The target may be V_Λ itself or a larger prescribed reflected rank.
All maximal antichains are covered through the stronger predense test.
-/
namespace UltimateL.Intro.WeakCollapse.Steel67
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive LargeCardinal Stationary
universe u
variable {M : Structure.{u}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "k" => ZF.modelsKP Z
local_alias "I" => kp_pair_l k
variable {w χ H Λ A U X Y T G δ ε V W P R : M.Domain}


set_predicate Point / point_m (w Λ b D X) in M using C,I,Z.1 :=
  ⟪Bh_elem_d(w,D,X) ∧ Formula.satisfies_cardinalLessOrEqual_iff(X,w) ∧
    b ∈ X ∧ ∃ U, Formula.satisfies_isUnion_iff(U,b) ∧
    (∃ t ∈ b, Sp_inter_d(U,X,t)) ∧
    ∀ δ ∈ Λ, δ ∈ X → SuccessorWoodin(δ) →
      ∀ W, v_sat_l(δ,W) → U ∈ W → ∀ P ∈ X, P ⊆ W →
        Ct_predense_d(w,W,P) → Ch_capture_d(P,X)⟫

variable {D b S : M.Domain}

theorem capture_trace (hw : M.IsOmega w) (rank : V_d I Λ V)
    (cond : Ct_cond_d I w V b) (vd : M.MemberSubset V D)
    (small : M.CardinalLessOrEqual I S w) :
    ∃ χ H Y X, Base C w χ H Y ∧ M.MemberSubset S Y ∧ M.mem D Y ∧
      M.mem Λ Y ∧ M.mem V Y ∧ Sp_inter_d D Y X ∧ Point C w Λ b D X := by
  have bv := cond.1.1
  obtain ⟨c,R,m,rel⟩ := smdl_membership_l I Z (X:=D) ⟨b,vd _ bv⟩
  obtain ⟨u,B,E,T,L,G,sk⟩ := ssk_exists_l I C hw c m.2.1
  let p : Fin 3 → M.Domain := fun j => [D,T,G].get j
  obtain ⟨P,fin,ps⟩ := ZF.finite_params_l I Z hw p
  obtainₛ Q, join := ⟪S ∪ P⟫
  have count := ZF.countable_union_two_l I Z hw small (ZF.finite_countable_l I Z hw fin) join
  obtain ⟨U,χ,H,Y,hu,base,qy,ly,vy,by',_,⟨t,tb,hit⟩,caught⟩ :=
    capture_hull C hw rank cond count
  have par j : M.mem (p j) Y := qy _ ((join _).mpr (.inr ((ps _).mpr ⟨j,rfl⟩)))
  obtain ⟨X,trace⟩ := sp_inter_exists_l k D Y
  obtain ⟨d,J,sub,el⟩ := base.restrict hw trace ⟨m,rel⟩ sk (par 1) (par 2)
  have xy : M.MemberSubset X Y := fun z zx => ((trace z).mp zx).1
  obtainₛ f, hf := ⟪X ↪ Y⟫ using I via xy
  obtain ⟨g,hg⟩ := base.count
  refine ⟨χ,H,Y,X,base,fun s hs => qy s ((join s).mpr (.inl hs)),par 0,ly,vy,trace,
    ⟨c,R,d,J,⟨m,rel⟩,sub,el⟩,ZF.exists_compositionInjection Z I hf hg,
    (trace b).mpr ⟨by',vd b bv⟩,U,hu,⟨t,tb,?_⟩,caught.trace rank vd trace⟩
  have vt := v_transitive_l I rank
  exact fun z => (hit z).trans ⟨fun h =>
    ⟨(trace z).mpr ⟨h.1,vd z (vt U (ft_support_rank_l I Z rank bv hu) z h.2)⟩,h.2⟩,
    fun h => ⟨xy z h.1,h.2⟩⟩

theorem stationary (hw : M.IsOmega w) (rank : V_d I Λ V)
    (cond : Ct_cond_d I w V b) (vd : M.MemberSubset V D) :
    ∃ S A, Cs_stationary_d I w D S A ∧
      ∀ X, M.mem X A ↔ Point C w Λ b D X := by
  obtainₛ P, power := ⟪𝒫(D)⟫
  obtainₛ A, spec := ⟪X ∈ P | Point(w,Λ,b,D,X)⟫ using I
  have read X : M.mem X A ↔ Point C w Λ b D X :=
    (spec X).trans ⟨And.right,fun h => ⟨(power X).mpr (h.1.subset_l I),h⟩⟩
  obtain ⟨S,space⟩ := ZF.fseq_space_exists_l I Z hw D
  have meet F (test : M.IsSetFunctionFromTo I F S D) : ∃ X, M.mem X A ∧ Fs_closed_d I w F X := by
    obtain ⟨L,fin,ll⟩ := ZF.finite_params_l I Z hw (fun _ : Fin 1 => F)
    obtain ⟨χ,H,Y,X,base,ly,_,_,_,trace,point⟩ := capture_trace C hw rank cond vd
      (ZF.finite_countable_l I Z hw fin)
    exact ⟨X,(read X).mpr point,base.closed hw trace (ly F ((ll F).mpr ⟨0,rfl⟩)) test⟩
  have bd := vd b cond.1.1
  obtainₛ F, constant, _ := ⟪S ↦ b⟫ using I via bd
  obtain ⟨X,hx,_⟩ := meet F constant
  exact ⟨S,A,⟨⟨space,fun X h => ((read X).mp h).1.subset_l I,⟨X,hx⟩,meet⟩,
    fun X h => ((read X).mp h).2.1⟩,read⟩

theorem steel_6_7 (hw : M.IsOmega w) (rank : V_d I Λ V)
    (cond : Ct_cond_d I w V b) :
    ∃ S A, Cs_stationary_d I w V S A ∧
      ∀ X, M.mem X A ↔ Point C w Λ b V X :=
  stationary C hw rank cond (fun _ h => h)

#print axioms capture_trace
#print axioms stationary
#print axioms steel_6_7
end UltimateL.Intro.WeakCollapse.Steel67
