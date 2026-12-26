import ColumnVpPayloadTable
namespace UltimateL.RouteCol
open YesMetaZFC.SetTheory Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax LargeCardinal FilterZF
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing UltimateL.Intro UltimateL.Intro.Wadge UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K

/-- The canonical norm table is hereditary even though the ambient
least-code definition quantifies over the entire ambient universe. -/
theorem vp_norm_table_hb {p q d θ A : M.Domain}
    (oθ : M.IsOrdinal θ) (dh : Hb_d q d) (po : Ob_d q p) (do' : Ob_d p d)
    (table : VpNormTable Z p d θ A) : Hb_d q A := by
  apply ha_of_members_l Z (oa_bracket_l.mpr (ob_trans_l Z po (vp_norm_table_od Z table oθ do')))
  intro u ua
  obtain ⟨a,F,pr⟩ := table.1 u ua
  obtain ⟨aθ,row⟩ := (table.2 a F).mp ⟨u,pr,ua⟩
  have hf : Hb_d q F := by
    rcases row with ⟨aemp,emp⟩|⟨o,oa,C,cs,Fmin⟩
    · have eq : F=a := Z.1.eq_of_same_members _ _ fun x=>⟨fun h=>(emp x h).elim,fun h=>(aemp x h).elim⟩
      exact eq.symm ▸ ha_ordinal_l Z false q (oθ.mem aθ)
    · obtain ⟨fC,k,code,_⟩ := Fmin
      exact vp_od_graph_hb Z dh (oθ.mem aθ) ((cs F).mp fC).1
        (ob_trans_l Z po ((ob_code_l I Z).mpr ⟨k,code⟩))
  exact ha_kpair_l Z (ha_ordinal_l Z false q (oθ.mem aθ)) hf pr

/-- Local access to every canonical norm row, with the absent zero row
handled literally. There is no need to have the ambient power set of d
inside HOD_q. -/
theorem vp_norm_table_local {p q : M.Domain}
    {d θ : (hb_model_l Z q).Domain}
    (po : Ob_d q p) (do' : Ob_d p d.val)
    (oθ : (hb_model_l Z q).IsOrdinal θ)
    (hit : ∀a,M.mem a θ.val→(∃o,M.mem o a)→
      ∃F,M.IsSetFunctionFromTo I F d.val a∧M.IsSetSurjectiveOnto I F d.val a∧Ob_d p F) :
    ∃ A : (hb_model_l Z q).Domain,
      let H := hb_model_l Z q
      let J := kp_pair_l (ZF.modelsKP (hb_model_zf_l Z q))
      Ob_d p A.val∧H.IsSetFunction J A∧H.IsDomainOf J θ A∧
      (∀a F,Rd_entry_d a F A→∀u,H.mem u F→∃y b,H.mem y d∧H.mem b a∧KPair_d H u y b)∧
      (∀a F,Rd_entry_d a F A→(∃o,H.mem o a)→H.IsSetFunctionFromTo J F d a∧H.IsSetSurjectiveOnto J F d a) := by
  let H := hb_model_l Z q
  let W := hb_model_zf_l Z q
  let J := kp_pair_l (ZF.modelsKP W)
  let e : FullMap H M := ⟨Subtype.val,fun _ _ h=>Subtype.ext h,
    fun a y=>⟨fun h=>⟨⟨y,ha_trans_l a.property h⟩,h,rfl⟩,fun ⟨b,h,eq⟩=>eq ▸ h⟩⟩
  have oθM := (image_ordinal_kp_iff_l e.map e.inj e.full (ZF.modelsKP W) K).mp oθ
  obtain ⟨A,V,af,table,read⟩ := vp_norm_table_exists Z oθM hit
  let B : H.Domain := ⟨A,vp_norm_table_hb Z oθM d.property po do' table⟩
  have ent (a F : H.Domain) := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 a F B
  have bound (a : H.Domain) (ha : H.mem a θ) : ∃F : H.Domain,Rd_entry_d a F B := by
    obtain ⟨F,edge⟩ := (af.2.1 a.val).mp ha
    obtain ⟨a',F',entry,ea,_⟩ := image_entry_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full
      (show Rd_entry_d (e.map a) F (e.map B) from edge)
    exact ⟨F',e.inj ea ▸ entry⟩
  have bf : H.IsSetFunction J B := by
    refine ⟨?_,?_⟩
    · intro u ub
      obtain ⟨a,F,pr⟩ := af.1.1 u.val ub
      obtain ⟨a',F',pair,ea,ef⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full (show KPair_d M (e.map u) a F from pr)
      exact ⟨a',F',pair⟩
    · intro a F F' aF aF'
      exact e.inj (af.1.2 a.val F.val F'.val ((ent a F).mp aF) ((ent a F').mp aF'))
  refine ⟨B,vp_norm_table_od Z table oθM do',bf,?_,?_,?_⟩
  · intro a
    exact ⟨bound a,fun ⟨F,edge⟩=>(af.2.1 a.val).mpr ⟨F.val,(ent a F).mp edge⟩⟩
  · intro a F aF u uf
    have ar := (table.2 a.val F.val).mp ((ent a F).mp aF)
    rcases ar.2 with ⟨_,emp⟩|⟨o,oa,C,cs,gmin⟩
    · exact (emp u.val uf).elim
    · obtain ⟨y,yd,b,ba,pair⟩ := (fn0_of_function_l K ((cs F.val).mp gmin.1).1).1 u.val uf
      obtain ⟨y',yd',ey⟩ := (e.full d y).mp yd
      obtain ⟨b',ba',eb⟩ := (e.full a b).mp ba
      exact ⟨y',b',yd',ba',(image_kpair_iff_l (ZF.modelsKP W) Z.1 e.map e.inj e.full).mpr (ey.symm ▸ eb.symm ▸ pair)⟩
  · intro a F aF ne
    obtain ⟨o,oa⟩ := ne
    obtain ⟨ff,fo,_⟩ := read a.val F.val ((ent a F).mp aF) ⟨o.val,oa⟩
    refine ⟨function_down Z W e ff,?_⟩
    intro b ba
    obtain ⟨y,yd,yb⟩ := fo b.val ba
    obtain ⟨y',yd',rfl⟩ := (e.full d y).mp yd
    exact ⟨y',yd',(image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 ..).mpr yb⟩
end UltimateL.RouteCol
#print axioms UltimateL.RouteCol.vp_norm_table_local

