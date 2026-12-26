import UBVopenkaOrdinalLos
namespace UltimateL.HODSeat.RelativeDegree.Vopenka
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z

theorem vp_lift_complement {D U V R T f g : M.Domain}
    (ultra : Maximal_d (ℳ:=M) D U) (ff : M.IsSetFunctionFromTo J f D V)
    (gg : M.IsSetFunctionFromTo J g D V)
    (comp : ∀ d i j,M.mem d D → M.mem i V → M.mem j V →
      (VpHere T d i j ↔ ¬ VpHere R d i j)) :
    VpLift U T f g ↔ ¬ VpLift U R f g := by
  constructor
  · rintro ⟨A,au,hit⟩ ⟨B,bu,hit'⟩
    obtain ⟨C,cu,ca,cb⟩ := ultra.1.2.2.2 A B au bu
    obtain ⟨d,dc⟩ := ultra.2.1 C cu
    obtain ⟨i,j,di,dj,h⟩ := hit d (ca d dc)
    obtain ⟨i',j',di',dj',h'⟩ := hit' d (cb d dc)
    have ei := ff.1.2 d i' i di' di
    have ej := gg.1.2 d j' j dj' dj
    exact (comp d i j (ultra.1.1 C cu d dc) (ff.output_mem_of_pairMember di)
      (gg.output_mem_of_pairMember dj)).mp h (ei ▸ ej ▸ h')
  · intro no
    obtainₛ A,law := ⟪d ∈ D | ∃ i j,rd_entry0_sat_l(d,i,f) ∧ rd_entry0_sat_l(d,j,g) ∧ VpHere(R,d,i,j)⟫
    obtainₛ B,blaw := ⟪d ∈ D | d ∉ A⟫
    obtainₛ P,pow := ⟪𝒫(D)⟫
    rcases maximal_decides_d K pow ultra (fun d da=>((law d).mp da).1) blaw with au|bu
    · exact (no ⟨A,au,fun d da=>((law d).mp da).2⟩).elim
    · refine ⟨B,bu,fun d db=>?_⟩
      obtain ⟨dd,na⟩ := (blaw d).mp db
      obtain ⟨i,iv,di⟩ := ff.2.2 d dd
      obtain ⟨j,jv,dj⟩ := gg.2.2 d dd
      exact ⟨i,j,di,dj,(comp d i j dd iv jv).mpr
        (fun h=>na ((law d).mpr ⟨dd,i,j,di,dj,h⟩))⟩

theorem vp_lift_conjunction {D U V R T W f g : M.Domain}
    (filter : IsFilter_d (ℳ:=M) D U)
    (ff : M.IsSetFunctionFromTo J f D V) (gg : M.IsSetFunctionFromTo J g D V)
    (read : ∀ d i j,M.mem d D → M.mem i V → M.mem j V →
      (VpHere W d i j ↔ VpHere R d i j ∧ VpHere T d i j)) :
    VpLift U W f g ↔ VpLift U R f g ∧ VpLift U T f g := by
  constructor
  · rintro ⟨A,au,h⟩
    have yes d (da : M.mem d A) : ∃ i j,Rd_entry_d d i f ∧ Rd_entry_d d j g ∧
        VpHere R d i j ∧ VpHere T d i j := by
      obtain ⟨i,j,di,dj,rel⟩ := h d da
      exact ⟨i,j,di,dj,(read d i j (filter.1 A au d da)
        (ff.output_mem_of_pairMember di) (gg.output_mem_of_pairMember dj)).mp rel⟩
    exact ⟨⟨A,au,fun d da=>(yes d da).elim fun i h=>h.elim fun j h=>⟨i,j,h.1,h.2.1,h.2.2.1⟩⟩,
      ⟨A,au,fun d da=>(yes d da).elim fun i h=>h.elim fun j h=>⟨i,j,h.1,h.2.1,h.2.2.2⟩⟩⟩
  · rintro ⟨⟨A,au,ha⟩,⟨B,bu,hb⟩⟩
    obtain ⟨C,cu,ca,cb⟩ := filter.2.2.2 A B au bu
    refine ⟨C,cu,fun d dc=>?_⟩
    obtain ⟨i,j,di,dj,h⟩ := ha d (ca d dc)
    obtain ⟨i',j',di',dj',h'⟩ := hb d (cb d dc)
    have ei := ff.1.2 d i' i di' di
    have ej := gg.1.2 d j' j dj' dj
    exact ⟨i,j,di,dj,(read d i j (filter.1 C cu d dc)
      (ff.output_mem_of_pairMember di) (gg.output_mem_of_pairMember dj)).mpr
      ⟨h,ei ▸ ej ▸ h'⟩⟩

#print axioms vp_lift_complement
#print axioms vp_lift_conjunction
end UltimateL.HODSeat.RelativeDegree.Vopenka
