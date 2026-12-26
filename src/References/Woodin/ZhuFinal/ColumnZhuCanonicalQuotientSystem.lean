import ColumnZhuCanonicalPacket
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
open UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 3200000

/-- One genuine quotient code, independent of all proposed
strategies. Every proposed strategy admits a countable closed range
on every measure-one set of the degree space, and that one local
factor is sound and covers all its local payoff reals. -/
theorem vp_actual_canonical_quotient_system
    {w R A D U B₀ F V X B Q cf C₀ z0 t0 t1 t2 t3 t4 t5 : M.Domain}
    (hw : M.IsOmega w) (dc : Dc_d J w) (tags : VpSixTags w t0 t1 t2 t3 t4 t5)
    (ultra : Maximal_d (ℳ:=M) D U) (cc : FilterZF.Cc_d w D U)
    (secs : RelSectionSet D F V X) (ff : M.IsSetFunctionFromTo J F D B)
    (range : M.IsUnionOf V B)
    (ford : ∀ d a,Rd_entry_d d a F → M.IsOrdinal a)
    (zero : ∀ d a,Rd_entry_d d a F → M.mem z0 a) (oz : M.IsOrdinal z0)
    (zV : M.mem z0 V) (quo : RelQuotient U X Q)
    (cfF : M.IsSetFunctionFromTo J cf D C₀) (large : M.mem B₀ U)
    (counted : ∀ d a,M.mem d B₀ → Rd_entry_d d a F →
      ∃ e,M.IsSetFunctionFromTo J e w a ∧ M.IsSetSurjectiveOnto J e w a)
    (payload : ∀ d h,M.mem d B₀ → Rd_entry_d d h F →
      ∃ a b l z E T,VpPortableCode w R A cf d h a b l z E T) :
    ∃ Kd S G k0 C B' L z E T,VpCanonRows Z w cf D V t0 t1 t2 t3 t4 t5 Kd S G ∧ KPair_d M k0 t0 t0 ∧
      VpQFields U G Q Kd t0 t1 t3 t4 t5 k0 C B' L E T ∧ (∀ q,M.mem q Q → (VpQAtom U G t2 k0 q q ↔ q=z)) ∧ M.mem z Q ∧
      (∀ q k,Rd_entry_d q k T → ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m) ∧ ∀ H σ,Fseq_space_d J w Q H → M.IsSetFunctionFromTo J σ H Q →
        ∀ A₀,M.mem A₀ U →
          ∃ d P e,M.mem d A₀ ∧ M.MemberSubset P Q ∧ M.IsSetFunctionFromTo J e w P ∧
            M.IsSetSurjectiveOnto J e w P ∧
            (∀ h,M.mem h H → ∀ q,Rd_entry_d h q σ →
              (∀ t,VpRange h t → M.mem t P) → M.mem q P) ∧
            VpGameGood R A C B' L z E T P ∧
            (∀ y,M.mem y A → M.mem y d → VpGameOutput C B' L z E T P y) := by
  obtain ⟨π,πf,classLaw,πonto⟩ := vp_class_map Z ultra.1 secs quo
  obtain ⟨Kd,S,G,G₀,kp,cp,ct,Gf,rows⟩ := vp_code_row_family Z
    (cf:=cf) (D:=D) (V:=V) (t0:=t0) (t1:=t1) (t2:=t2) (t3:=t3) (t4:=t4) (t5:=t5) hw
  obtain ⟨k0,kpair⟩ := J.total t0 t0
  have k0d := (kp k0).mpr ⟨t0,tags.w0,t0,tags.w0,kpair⟩
  obtain ⟨C,B',L,E,T,fields⟩ := vp_quotient_fields Z (U:=U) (G:=G) (Q:=Q) (Kd:=Kd)
    (t0:=t0) (t1:=t1) (t3:=t3) (t4:=t4) (t5:=t5) (k0:=k0)
  have actual d h (db : M.mem d B₀) (dh : Rd_entry_d d h F) :
      ∃ a b l z E T,VpLocalTuple cf d a b l z E T ∧ M.mem z h := by
    obtain ⟨a,b,l,z,E,T,p⟩ := payload d h db dh
    exact ⟨a,b,l,z,E,T,p.tuple,p.sa z p.za⟩
  obtain ⟨z,zQ,bottom⟩ := vp_quotient_bottom Z hw tags ultra secs quo ff range cfF zero πf
    classLaw Gf cp rows k0d large actual
  have digitBound q k (qk : Rd_entry_d q k T) : ∃ n m,M.mem n w ∧ M.mem m w ∧ KPair_d M k n m := by
    obtain ⟨n,nw,m,mw,pair⟩ := (kp k).mp ((fields.digits q k).mp qk).2.1
    exact ⟨n,m,nw,mw,pair⟩
  refine ⟨Kd,S,G,k0,C,B',L,z,E,T,⟨kp,cp,G₀,Gf,rows⟩,kpair,fields,bottom,zQ,digitBound,fun H σ Hf σf A₀ a₀u=>?_⟩
  obtain ⟨D',du,db,da₀⟩ := ultra.1.2.2.2 B₀ A₀ large a₀u
  obtain ⟨d,h,v,dd',dh,iso,inj,closed⟩ := vp_actual_strategy_closed_factor Z hw dc ultra cc
    secs ff range ford zero oz zV quo πf πonto classLaw ct Gf Hf σf du
    (fun d h dd' dh=>counted d h (db d dd') dh)
  have dd := ultra.1.1 D' du d dd'
  have hV : M.MemberSubset h V := fun i ih=>(range i).mpr ⟨h,ff.output_mem_of_pairMember dh,ih⟩
  obtain ⟨a,b,l,z',E',T',p⟩ := payload d h (db d dd') dh
  obtain ⟨e,ef,eo⟩ := counted d h (db d dd') dh
  obtain ⟨f,ff',fr⟩ := ZF.fseq_compose_l J Z inj.1 ef
  obtain ⟨P,Pct,Plaw,Psub⟩ := vp_counted_range Z hw ff'
  have range' q : M.mem q P ↔ VpRange v q := by
    refine (Plaw q).trans ⟨?_,?_⟩
    · rintro ⟨n,nq⟩
      obtain ⟨i,ni,iq⟩ := (fr.2 n q).mp nq
      exact ⟨i,iq⟩
    · rintro ⟨i,iq⟩
      obtain ⟨n,nw,ni⟩ := eo i (inj.1.input_mem_of_pairMember iq)
      exact ⟨n,(fr.2 n q).mpr ⟨i,ni,iq⟩⟩
  have fP : M.IsSetFunctionFromTo J f w P := ⟨ff'.1,ff'.2.1,fun n nw=>by
    obtain ⟨q,_,nq⟩ := ff'.2.2 n nw
    exact ⟨q,(Plaw q).mpr ⟨n,nq⟩,nq⟩⟩
  have fonto : M.IsSetSurjectiveOnto J f w P := by
    intro q qP
    obtain ⟨n,nq⟩ := (Plaw q).mp qP
    exact ⟨n,ff'.input_mem_of_pairMember nq,nq⟩
  have decode := vp_actual_iso_decode Z hw tags cfF dd hV p kp k0d cp Gf rows fields bottom iso inj range'
  exact ⟨d,P,f,da₀ d dd',Psub,fP,fonto,
    fun h hH q hq hit=>(range' q).mpr (closed h hH q hq (fun t tr=>(range' t).mp (hit t tr))),
    fun y yr out=>p.sound y yr ((decode y).mp out),
    fun y ya yd=>(decode y).mpr (p.complete y ya yd)⟩

#print axioms vp_actual_canonical_quotient_system
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
