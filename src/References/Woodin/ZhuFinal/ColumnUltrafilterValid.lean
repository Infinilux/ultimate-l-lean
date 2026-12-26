import ColumnUltrafilterStages
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.HODSeat.UBScaleSource
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

set_predicate ValidFilterAt / validFilterAt_m (X F₀ G a F) in M :=
  ⟪filter_sat_d(X,F) ∧ Proper_d(F) ∧ F₀ ⊆ F ∧
    (∀ b ∈ a,∀ C,rd_entry0_sat_l(b,C,G) → C ⊆ F)⟫

include Z in
theorem old_filter_is_proper {X Y F₀ G a F α P : M.Domain}
    (pow : M.IsPowerSetOf Y X) (o : M.IsOrdinal a)
    (_aα : M.MemberSubset a α) (fp : M.IsSetFunctionFromTo J G α P)
    (base : IsFilter_d X F₀ ∧ Proper_d F₀)
    (valid : ∀ b C,M.mem b a → Rd_entry_d b C G → ValidFilterAt X F₀ G b C)
    (read : OldFilter (M:=M) Y F₀ G a F) :
    IsFilter_d X F ∧ Proper_d F ∧ M.MemberSubset F₀ F ∧
      (∀ b C,M.mem b a → Rd_entry_d b C G → M.MemberSubset C F) := by
  have baseSub : M.MemberSubset F₀ F := fun t tf=>(read t).mpr ⟨(pow t).mpr (base.1.1 t tf),.inl tf⟩
  have prevSub b C (ba : M.mem b a) (bc : Rd_entry_d b C G) : M.MemberSubset C F :=
    fun t tc=>(read t).mpr ⟨(pow t).mpr ((valid b C ba bc).1.1 t tc),.inr ⟨b,ba,C,bc,tc⟩⟩
  refine ⟨⟨fun t tf=>(pow t).mp ((read t).mp tf).1,baseSub X base.1.2.1,?_,?_⟩,?_,baseSub,prevSub⟩
  · intro s t sf st tx
    rcases ((read s).mp sf).2 with sb|⟨b,ba,C,bc,sc⟩
    · exact baseSub t (base.1.2.2.1 s t sb st tx)
    · exact prevSub b C ba bc t ((valid b C ba bc).1.2.2.1 s t sc st tx)
  · intro s t sf tf
    have merge {C : M.Domain} (filt : IsFilter_d X C) (sC : M.mem s C) (tC : M.mem t C) (CF : M.MemberSubset C F) :
        ∃ r,M.mem r F ∧ M.MemberSubset r s ∧ M.MemberSubset r t := by
      obtain ⟨r,rc,rs,rt⟩ := filt.2.2.2 s t sC tC
      exact ⟨r,CF r rc,rs,rt⟩
    rcases ((read s).mp sf).2 with sb|⟨b,ba,B,bc,sB⟩
    · rcases ((read t).mp tf).2 with tb|⟨c,ca,C,cc,tC⟩
      · exact merge base.1 sb tb baseSub
      · exact merge (valid c C ca cc).1 ((valid c C ca cc).2.2.1 s sb) tC (prevSub c C ca cc)
    · rcases ((read t).mp tf).2 with tb|⟨c,ca,C,cc,tC⟩
      · exact merge (valid b B ba bc).1 sB ((valid b B ba bc).2.2.1 t tb) (prevSub b B ba bc)
      · rcases KP.ordinal_trichotomy_l K (o.mem ba) (o.mem ca) with eq|bct|cbt
        · subst c
          obtain rfl := fp.1.2 b B C bc cc
          exact merge (valid b B ba bc).1 sB tC (prevSub b B ba bc)
        · exact merge (valid c C ca cc).1 ((valid c C ca cc).2.2.2 b bct B bc s sB) tC (prevSub c C ca cc)
        · exact merge (valid b B ba bc).1 sB ((valid b B ba bc).2.2.2 c cbt C cc t tC) (prevSub b B ba bc)
  · intro s sf
    rcases ((read s).mp sf).2 with sb|⟨b,ba,C,bc,sc⟩
    · exact base.2 s sb
    · exact (valid b C ba bc).2.1 s sc

include Z in
theorem every_filter_stage_valid {X Y F₀ E α P G : M.Domain}
    (pow : M.IsPowerSetOf Y X) (base : IsFilter_d X F₀ ∧ Proper_d F₀)
    (enum : M.IsSetFunctionFromTo J E α Y) (oα : M.IsOrdinal α) (fn : M.IsSetFunctionFromTo J G α P)
    (law : ∀ a H,Rd_entry_d a H G → FilterStage (M:=M) X Y F₀ E G a H) :
    ∀ a H,Rd_entry_d a H G → ValidFilterAt X F₀ G a H := by
  obtainₛ D,dr := ⟪a ∈ α | ∃ H,rd_entry0_sat_l(a,H,G) ∧ ¬ValidFilterAt(X,F₀,G,a,H)⟫
  have no : ∀ a,¬ M.mem a D := by
    intro a ad
    obtain ⟨i,id,imin⟩ := KP.mem_minimal_exists_d K ⟨a,ad⟩
    obtain ⟨iα,H,iH,bad⟩ := (dr i).mp id
    have prev b C (bi : M.mem b i) (bc : Rd_entry_d b C G) : ValidFilterAt X F₀ G b C :=
      Classical.byContradiction (fun bad=>imin b ((dr b).mpr ⟨oα.transitive i iα b bi,C,bc,bad⟩) bi)
    obtain ⟨F,B,C,fr,iB,cr,step⟩ := law i H iH
    obtain ⟨filt,proper,fs,earlier⟩ := old_filter_is_proper Z pow (oα.mem iα)
      (oα.transitive i iα) fn base prev fr
    obtain ⟨_,h⟩ := step.resolve_left (fun h=>h.1 ⟨filt,proper⟩)
    rcases h with ⟨cF,rfl⟩|⟨ncF,hr⟩
    · exact bad ⟨filt,proper,fs,fun b bi C bc=>earlier b C bi bc⟩
    · have BX : M.MemberSubset B X := (pow B).mp (enum.output_mem_of_pairMember iB)
      obtain ⟨H',hf,fh,bh,read⟩ := adjoin_exists_d K pow filt BX
      have eq := Z.1.eq_of_same_members H' H (fun x=>(read x).trans (hr x).symm)
      subst H'
      exact bad ⟨hf,adjoin_proper_d filt cr hr ncF,fun x xf=>fh x (fs x xf),
        fun b bi C bc x xc=>fh x (earlier b C bi bc x xc)⟩
  intro a H aH
  exact Classical.byContradiction (fun bad=>no a ((dr a).mpr ⟨fn.input_mem_of_pairMember aH,H,aH,bad⟩))

theorem internal_ultrafilter_extension (AC : M.Models ZFC) {X F₀ : M.Domain}
    (base : IsFilter_d X F₀ ∧ Proper_d F₀) :
    ∃ U,Maximal_d X U ∧ M.MemberSubset F₀ U := by
  let Z0 := ZFC.models_zf_l AC
  let I := kp_pair_l (ZF.modelsKP Z0)
  obtain ⟨Y,pow⟩ := ZF.exists_powerSet Z0 X
  obtain ⟨α,card,E,bij⟩ := ZFC.cardinal_rep_l I AC Y
  have fsub : M.MemberSubset F₀ Y := fun x xf=>(pow x).mpr (base.1.1 x xf)
  obtain ⟨P,G,pp,fn,law⟩ := filter_stage_recursion Z0 pow fsub bij.1.1 card.1
  have valid := every_filter_stage_valid Z0 pow base bij.1.1 card.1 fn law
  obtainₛ U,ur := ⟪t ∈ Y | t ∈ F₀ ∨ AttrOld(G,α,t)⟫
  obtain ⟨filt,proper,fs,earlier⟩ := old_filter_is_proper Z0 pow card.1 (fun _ h=>h) fn base
    (fun b C _ bc=>valid b C bc) ur
  refine ⟨U,maximal_of_decides_d (ZF.modelsKP Z0) filt proper ?_,fs⟩
  intro B C BX cr
  obtain ⟨a,aa,ab⟩ := bij.2 B ((pow B).mpr BX)
  obtain ⟨H,HP,ah⟩ := fn.2.2 a aa
  obtain ⟨F,B',C',fr,ab',cr',step⟩ := law a H ah
  obtain rfl := bij.1.1.1.2 a B B' ab ab'
  obtain rfl : C=C' := Z0.1.eq_of_same_members C C' fun x=>(cr x).trans (cr' x).symm
  obtain ⟨filt',proper',fs',earlier'⟩ := old_filter_is_proper Z0 pow (card.1.mem aa) (card.1.transitive a aa)
    fn base (fun b C _ bc=>valid b C bc) fr
  obtain ⟨_,h⟩ := step.resolve_left (fun h=>h.1 ⟨filt',proper'⟩)
  rcases h with ⟨cf,rfl⟩|⟨nc,hr⟩
  · exact .inr (earlier a H aa ah C cf)
  · exact .inl (earlier a H aa ah B ((hr B).mpr ⟨BX,X,filt'.2.1,fun _ _ h=>h⟩))
#print axioms internal_ultrafilter_extension
#print axioms every_filter_stage_valid
#print axioms old_filter_is_proper
end UltimateL.RouteCol
