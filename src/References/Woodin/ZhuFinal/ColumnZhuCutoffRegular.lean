import ColumnZhuSmallUnion
import ColumnZhuAntichainUnionWitness
import UltimateL_WoodinGHSteelTrangParameterCarrier
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal LargeCardinal Pmax FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Sealing.Reduction UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
variable {M:Structure.{0}} (Z:M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 5000000

include Z in
theorem vp_scs_cutoff_regular {w R θ κ A δ H Q Y:M.Domain}
    (real:Baire_d J w R) (ad:AD_d J) (dc:Dc_d J w) (th:Theta J R θ)
    (card:M.IsInfiniteCardinal J w κ) (ar:M.MemberSubset A R) (ap:GhOrdinaryProjection Z w κ A)
    (cover:∀B,M.MemberSubset B R→(∃γ,M.IsOrdinal γ∧GhOrdinaryProjection Z w γ B)→
      Reduces (M:=M) w R B A∧GhOrdinaryProjection Z w κ B)
    (lim:M.IsLimitCardinal J δ) (wd:M.mem w δ)
    (spec:∀η,M.IsOrdinal η→(∃u,M.mem u η)→(GhPresentedNorm Z w R θ η↔M.mem η δ))
    (hf:M.IsSetFunctionFromTo J H δ Q)
    (rows:∀i B,Rd_entry_d i B H→GhTwoSuslin Z w R B)
    (union:∀x,M.mem x Y↔∃i B,Rd_entry_d i B H∧M.mem x B)
    (bad:¬GhTwoSuslin Z w R Y):
    M.IsRegularCardinal J δ:=by
  have noCof {η f:M.Domain} (ed:M.mem η δ) (ff:M.IsSetFunctionFromTo J f η δ)
      (cof:∀i,M.mem i δ→∃j a,M.mem j η∧Rd_entry_d j a f∧M.mem i a):False:=by
    have nonη:∃j,M.mem j η:=by
      obtain ⟨j,a,je,_,_⟩:=cof w wd
      exact ⟨j,je⟩
    have ηnorm: GhPresentedNorm Z w R θ η:=(spec η (lim.1.1.mem ed) nonη).mpr ed
    obtainₛ P,pw:=⟪𝒫(R)⟫
    obtainₛ (point) G,gf,gr:=⟪j∈η ↦ B∈P |∃a∈δ,rd_entry0_sat_l(j,a,f)∧
      ∀x,x∈B↔∃i∈a,∃C,rd_entry0_sat_l(i,C,H)∧x∈C⟫ using J
    case value =>
      intro j je
      obtain ⟨a,ad,ja⟩:=ff.2.2 j je
      obtainₛ B,br:=⟪x∈R |∃i∈a,∃C,rd_entry0_sat_l(i,C,H)∧x∈C⟫
      have law x:M.mem x B↔∃i,M.mem i a∧∃C,Rd_entry_d i C H∧M.mem x C:=
        (br x).trans ⟨And.right,fun h=>by
          obtain ⟨i,ia,C,ic,xc⟩:=h
          exact ⟨(rows i C ic).1 x xc,i,ia,C,ic,xc⟩⟩
      refine ⟨B,(pw B).mpr (fun x xb=>((br x).mp xb).1),⟨a,ad,ja,law⟩,?_⟩
      rintro C ⟨a',_,ja',law'⟩
      obtain rfl:=ff.1.2 _ _ _ ja ja'
      exact Z.1.eq_of_same_members _ _ fun x=>(law x).trans (law' x).symm
    have sc j B (jb:Rd_entry_d j B G):GhTwoSuslin Z w R B:=by
      obtain ⟨_,a,aδ,ja,law⟩:=(gr j B).mp jb
      by_cases ne:∃i,M.mem i a
      · have norm: GhPresentedNorm Z w R θ a:=(spec a (lim.1.1.mem aδ) ne).mpr aδ
        obtainₛ H',res:=⟪H ↾ a⟫ using J
        have h'f:=res.isSetFunctionFromTo hf (lim.1.1.transitive.memberSubset aδ)
        have rd i C:Rd_entry_d i C H'↔M.mem i a∧Rd_entry_d i C H:=res.2 i C
        exact vp_presented_index_scs_union Z real ad dc th card ar ap cover
          (lim.1.1.mem aδ) norm h'f (fun i C ic=>rows i C ((rd i C).mp ic).2)
          (fun x=>(law x).trans ⟨fun ⟨i,ia,C,ic,xc⟩=>⟨i,C,(rd i C).mpr ⟨ia,ic⟩,xc⟩,
            fun ⟨i,C,ic,xc⟩=>⟨i,((rd i C).mp ic).1,C,((rd i C).mp ic).2,xc⟩⟩)
      · have empty x (xb:M.mem x B):False:=by
          obtain ⟨i,ia,_,_,_⟩:=(law x).mp xb
          exact ne ⟨i,ia⟩
        exact gh_two_suslin_of_presented Z real ‹AD_d J› dc th (gh_presented_empty Z real ‹AD_d J› dc th empty)
    have uni x:M.mem x Y↔∃j B,Rd_entry_d j B G∧M.mem x B:=by
      constructor
      · intro xy
        obtain ⟨i,C,ic,xc⟩:=(union x).mp xy
        obtain ⟨j,a,je,ja,ia⟩:=cof i (hf.input_mem_of_pairMember ic)
        obtain ⟨B,_,jb⟩:=gf.2.2 j je
        obtain ⟨_,a',_,ja',law⟩:=(gr j B).mp jb
        obtain rfl:=ff.1.2 _ _ _ ja ja'
        exact ⟨j,B,jb,(law x).mpr ⟨i,ia,C,ic,xc⟩⟩
      · rintro ⟨j,B,jb,xb⟩
        obtain ⟨_,a,_,_,law⟩:=(gr j B).mp jb
        obtain ⟨i,_,C,ic,xc⟩:=(law x).mp xb
        exact (union x).mpr ⟨i,C,ic,xc⟩
    exact bad (vp_presented_index_scs_union Z real ad dc th card ar ap cover
      (lim.1.1.mem ed) ηnorm gf sc uni)
  have limit:M.IsLimitOrdinal δ:=⟨lim.1.1,⟨w,wd⟩,fun i id=>by
    obtain ⟨j,jd,_,ij⟩:=lim.2 i id
    exact ⟨j,jd,ij⟩⟩
  refine ⟨lim.1,limit.hasCofinalOrdinalSequence_self Z J,?_⟩
  rintro γ ⟨f,cf⟩
  rcases KP.ordinal_trichotomy_l K lim.1.1 cf.2.1.1.1.1 with eq|kg|gt
  · exact .inl eq
  · exact .inr kg
  · apply False.elim
    apply noCof gt cf.isSetFunctionFromTo
    intro i id
    obtain ⟨X,ran,un⟩:=cf.2.2.1.2.2
    obtain ⟨a,aX,ia⟩:=(un i).mp id
    obtain ⟨j,ja⟩:=(ran a).mp aX
    exact ⟨j,a,cf.isSetFunctionFromTo.input_mem_of_pairMember ja,ja,ia⟩

#print axioms vp_scs_cutoff_regular
end UltimateL.RouteCol
