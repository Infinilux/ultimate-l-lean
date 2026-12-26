import ColumnReadyNormStage
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "K₁" => ZF.models_kpi_l Z
set_option maxHeartbeats 2100000

theorem vp_prefix_at_stage_below {T R C α ℓ f Q : M.Domain}
    (trT : M.TransitiveSet T) (rT : M.mem R T) (cT : M.mem C T) (aT : M.mem ℓ T)
    (qT : M.mem Q T) (prod : ∀p,M.mem p Q ↔ ∃x,M.mem x R∧∃a,M.mem a ℓ ∧ KPair_d M p x a)
    (oa : M.IsOrdinal α) (ol : M.IsOrdinal ℓ) (la : M.MemberSubset ℓ α) (fn : M.IsSetFunctionFromTo I f R α)
    (onto : M.IsSetSurjectiveOnto I f R α)
    (compare : ∀ x y i j,Rd_entry_d x i f→ Rd_entry_d y j f→ (Rd_entry_d x y C ↔ M.mem i j)) :
    VpNormPrefixAt T R C ℓ := by
  apply ol.inductionWithin (fun a=> VpNormPrefixAt T R C a)
  · obtainₛ B,law := ⟪a∈ℓ | ¬ VpNormPrefixAt(T,R,C,a)⟫
    exact ⟨B,law⟩
  · intro a o'a le ih
    have subℓ : M.MemberSubset a ℓ := by
      rcases le with rfl|lt
      · exact fun _=>id
      · exact ol.transitive a lt
    have sub : M.MemberSubset a α := fun x hx=>la x (subℓ x hx)
    have aaT : M.mem a T := by
      rcases le with rfl|lt
      · exact aT
      · exact trT ℓ aT a lt
    obtain ⟨b,suc⟩ := KP.exists_successor K a
    obtain ⟨J,jJ⟩ := ja_value_exists_l T K₁ a
    obtain ⟨V,jV⟩ := ja_value_exists_l T K₁ b
    have step := jh_step_spec_l K₁ (ja_successor_l T K₁ o'a suc jJ jV)
    have trJ := ja_transitive_l T K₁ trT jJ
    have trV := ja_transitive_l T K₁ trT jV
    obtain ⟨W,wV,trW,jW⟩ := rd_transitive_enclosed_l K step.1 step.2.2 trJ
    have tw x (xT : M.mem x T) := trW J jW x (ja_seed_l T K₁ jJ x xT)
    let φ : Delta0UnarySchema 4 :=
      { code := closedₛ vp_norm_prefix_row_m (.bound 1) (.bound 2) (.bound 3) (.bound 4) .newest
        delta0 := deltaₛ vp_norm_prefix_row_delta .. }
    let ρ : Env M 4 := ⟨fun i=>[R,C,a,J].get i,fun _=>R⟩
    obtain ⟨H,hV,law⟩ := rd_separation_l K step.1 trV wV trW φ ρ
      (Fin.cases (tw R rT) (Fin.cases (tw C cT) (Fin.cases (tw a aaT) (Fin.cases jW (fun i=>i.elim0)))))
      (tw Q qT)
    have law' p : M.mem p H ↔ M.mem p Q ∧ VpNormPrefixRow R C a J p := by
      rw [law]
      simp only [schema_read,φ,vp_norm_prefix_row_read Z Z]
      rfl
    have typed p (pH : M.mem p H) : ∃x,M.mem x R∧∃i,M.mem i a∧KPair_d M p x i := by
      obtain ⟨_,x,xr,j,ja,pair,_⟩ := (law' p).mp pH
      exact ⟨x,xr,j,ja,pair⟩
    have read x j : Rd_entry_d x j H ↔ Rd_entry_d x j f ∧ M.mem j a := by
      constructor
      · rintro ⟨p,pair,pH⟩
        obtain ⟨_,y,yr,i,ia,pi,F,fJ,nx⟩ := (law' p).mp pH
        obtain ⟨rfl,rfl⟩ := kpair_injective_l M pair pi
        exact ⟨(vp_norm_next_iff Z oa (sub j ia) fn onto compare yr nx.1).mp nx,ia⟩
      · rintro ⟨xf,ja⟩
        obtain ⟨k,D,F,sc,jD,fd,pref⟩ := ih j ja
        have ksub : M.MemberSubset k a := fun t tk=> ((sc t).mp tk).elim
          (fun tj=>o'a.transitive j ja t tj)
          (fun e=>Z.1.eq_of_same_members t j e ▸ ja)
        have fJ := ja_mono_l T K₁ ksub jD jJ F fd
        have xr := fn.input_mem_of_pairMember xf
        obtain ⟨p,pair⟩ := I.total x j
        refine ⟨p,pair,(law' p).mpr ⟨(prod p).mpr ⟨x,xr,j,subℓ j ja,pair⟩,x,xr,j,ja,pair,F,fJ,?_⟩⟩
        exact (vp_norm_next_iff Z oa (sub j ja) fn onto compare xr pref).mpr xf
    exact ⟨b,V,H,suc,jV,hV,vp_prefix_of_read Z oa sub o'a fn onto compare typed read⟩

#print axioms vp_prefix_at_stage_below
end UltimateL.RouteCol

