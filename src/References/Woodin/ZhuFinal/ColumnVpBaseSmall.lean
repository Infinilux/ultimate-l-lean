import ColumnVpNormLocal
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (C : M.Models ZFC)
local_alias "Z" => ZFC.models_zf_l C
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

theorem vp_tc_subset_family_bound {w κ X Y : M.Domain}
    (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (xs : M.CardinalLessOrEqual I X κ)
    (ys : ∃D,Tc_d (M:=M) Y D∧M.CardinalLessOrEqual I D κ)
    (sub : ∀a,M.mem a X→M.MemberSubset a Y) :
    ∃D,Tc_d (M:=M) X D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨U,ut,uc⟩ := ys
  obtain ⟨V,vr⟩ := KP.exists_unionOfTwo K U X
  have vt : M.TransitiveSet V := by
    intro a av b ba
    apply (vr b).mpr
    left
    exact ((vr a).mp av).elim (fun au=>ut.1 a au b ba) (fun ax=>ut.1 Y ut.2.1 b (sub a ax b ba))
  have vc := ZF.infinite_union_two_l I Z hw inf uc xs vr
  obtain ⟨W,wr⟩ := KP.exists_insert K V X
  have wt : M.TransitiveSet W := by
    intro a aw b ba
    exact (wr b).mpr (.inl (((wr a).mp aw).elim (fun av=>vt a av b ba) (fun eq=>(vr b).mpr (.inr (eq ▸ ba)))))
  obtain ⟨D,dt⟩ := ZF.tc_exists_l I Z X
  exact ⟨D,dt,vp_card_subset C (dt.2.2 W wt ((wr X).mpr (.inr rfl))) (ZF.infinite_insert_l I Z hw inf vc wr)⟩

/-- Actual small transitive enclosure of the finite fixed list chosen
by the caller. This is a finite metatheoretic construction, not an
assumption of host or internal countable choice. -/
theorem vp_tc_finite_base {w κ : M.Domain} (hw : M.IsOmega w) (inf : M.IsInfiniteCardinal I w κ)
    (items : List M.Domain)
    (small : ∀x,x∈items→∃D,Tc_d (M:=M) x D∧M.CardinalLessOrEqual I D κ) :
    ∃B,M.TransitiveSet B∧M.CardinalLessOrEqual I B κ∧∀x,x∈items→M.mem x B := by
  induction items with
  | nil =>
    obtain ⟨e,emp⟩ := KP.exists_empty K
    exact ⟨e,fun a ha=> (emp a ha).elim,ZF.exists_inclusionInjection Z I (fun a ha=>(emp a ha).elim),by simp⟩
  | cons a l ih =>
    obtain ⟨U,ut,uc⟩ := small a (by simp)
    obtain ⟨V,vt,vc,read⟩ := ih (fun x hx=>small x (by simp [hx]))
    obtain ⟨B,br,bt,bc⟩ := vp_transitive_union C ut.1 vt w κ hw inf uc vc
    exact ⟨B,bt,bc,fun x hx=>by
      rcases List.mem_cons.mp hx with eq|old
      · exact (br x).mpr (.inl (eq.symm ▸ ut.2.1))
      · exact (br x).mpr (.inr (read x old))⟩

theorem vp_finite_history_tc_bound {w κ T : M.Domain} (hw : M.IsOmega w)
    (inf : M.IsInfiniteCardinal I w κ) (space : Fseq_space_d I w w T) :
    ∃D,Tc_d (M:=M) T D∧M.CardinalLessOrEqual I D κ := by
  obtain ⟨J,num⟩ := gs_number_exists_l I Z hw space
  obtain ⟨f,fi⟩ := inf.2
  have ts := ZF.exists_compositionInjection Z I num.function fi
  obtain ⟨W,prod⟩ := ZF.exists_cartesianProduct Z I w w
  have ws := vp_tc_ordinal_bound C hw inf (hw.isOrdinal K) inf.2
  have tcW := vp_tc_relation_bound C hw inf ws ws (fun p hp=>by obtain ⟨x,xw,y,yw,pr⟩ := (prod p).mp hp; exact ⟨x,y,xw,yw,pr⟩)
  apply vp_tc_subset_family_bound C hw inf ts tcW
  intro a aT p pa
  obtain ⟨n,nw,fn⟩ := (space a).mp aT
  obtain ⟨x,hx,y,hy,pr⟩ := (fn0_of_function_l K fn).1 p pa
  exact (prod p).mpr ⟨x,(hw.isOrdinal K).transitive n nw x hx,y,hy,pr⟩

#print axioms vp_finite_history_tc_bound
end UltimateL.RouteCol
