import UBOrdPrefixClock
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro.RankMarker UltimateL.RouteOrdGame
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {w γ R U π s t k l n m L F X : M.Domain}

include Z in
theorem common_prefix_eq {a b c : M.Domain}
    (af : Fn0_d w γ a) (bf : Fn0_d w γ b)
    (cf : Fn0_d n γ c) (ca : M.MemberSubset c a) (cb : M.MemberSubset c b)
    (kn : M.MemberSubset k n) : PrefixEq (D:=M) k γ a b := by
  intro i ik v vv
  obtain ⟨d,_,id'⟩ := cf.2.1 i (kn i ik)
  obtain ⟨p,ip,pC⟩ := id'
  have da : Rd_entry_d i d a := ⟨p,ip,ca p pC⟩
  have db : Rd_entry_d i d b := ⟨p,ip,cb p pC⟩
  exact ⟨fun h=>(fn0_function_l K af).1.2 i d v da h ▸ db,
    fun h=>(fn0_function_l K bf).1.2 i d v db h ▸ da⟩

include Z in
theorem clock_monotone (a : OrdClockChoice (M:=M) w γ R U π s k)
    (b : OrdClockChoice (M:=M) w γ R U π t l) (kw : M.mem k w)
    (st : M.MemberSubset s t) : M.MemberSubset k l := by
  -- Keep the existing public parameter for compatibility.
  have _ := Z
  obtain ⟨n,nw,sf,kn,kknown,_⟩ := a
  obtain ⟨m,mw,tf,_,_,max⟩ := b
  have nm : M.MemberSubset n m := by
    intro i ii
    obtain ⟨x,_,p,h,ps⟩ := sf.2.1 i ii
    exact (tf.bound_l ⟨p,h,st p ps⟩).1
  exact max k kw (fun i hi=>nm i (kn i hi)) (known_extend kknown st)

include Z in
theorem continuous_prefix_known {p : M.Domain}
    (hw : M.IsOmega w) (runs : M.IsFunctionSpace J U w γ)
    (real : Baire_d J w R) (fn : Fn0_d U R π)
    (cont : OrdContinuous (D:=M) w γ U R π)
    (pf : Fn0_d w γ p) (nw : M.mem n w) :
    ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ ∃ s, Fn0_d m γ s ∧ M.MemberSubset s p ∧
      OrdKnown (M:=M) w R U π s n := by
  -- Keep the existing public parameter for compatibility.
  have _ := real
  have pu := (runs p).mpr (fn0_function_l K pf)
  obtain ⟨k,kw,same⟩ := cont p pu n nw
  have ow := hw.isOrdinal K
  obtain ⟨m,mw,nm,km⟩ : ∃ m, M.mem m w ∧ M.MemberSubset n m ∧ M.MemberSubset k m := by
    rcases ow.compare_eq_l Z.1 nw kw with eq|nk|kn
    · exact ⟨k,kw,fun x hx=>eq ▸ hx,fun _ hx=>hx⟩
    · exact ⟨k,kw,(ow.mem kw).transitive.memberSubset nk,fun _ hx=>hx⟩
    · exact ⟨n,nw,fun _ hx=>hx,(ow.mem nw).transitive.memberSubset kn⟩
  obtain ⟨s,sf,sr,_⟩ := ds_prefix_l J Z hw (fn0_function_l K pf) mw
  have sp := (ds_restrict_iff_l J sf (fn0_function_l K pf).1).mp sr
  refine ⟨m,mw,nm,s,fn0_of_function_l K sf,sp,?_⟩
  intro a au b bu sa sb x xr y yr ax by'
  obtain ⟨z,zr,pz⟩ := fn.2.1 p pu
  have pa := common_prefix_eq Z pf (fn0_of_function_l K ((runs a).mp au)) (fn0_of_function_l K sf) sp sa km
  have pb := common_prefix_eq Z pf (fn0_of_function_l K ((runs b).mp bu)) (fn0_of_function_l K sf) sp sb km
  intro i ii j jw
  exact (same a au pa z zr x xr pz ax i ii j jw).symm.trans
    (same b bu pb z zr y yr pz by' i ii j jw)

set_predicate OrdPrefixOut / ordPrefixOut_m (w R U π L s v) in M using Z.1 :=
  ⟪∃ k ∈ w, rd_entry0_sat_l(s,k,L) ∧ Fn0_d(k,w,v) ∧
    ∃ a ∈ U, s ⊆ a ∧ ∃ b ∈ R, rd_entry0_sat_l(a,b,π) ∧ v ⊆ b⟫

include Z in
theorem prefix_output_exists
    {I : M.Domain} {d : M.Domain} (hw : M.IsOmega w) (dg : M.mem d γ)
    (runs : M.IsFunctionSpace J U w γ) (finite : Fseq_space_d J w γ F)
    (words : Fseq_space_d J w w I) (real : Baire_d J w R)
    (fn : Fn0_d U R π) (clock : Fn0_d F w L)
    (clockLaw : ∀ s k,Rd_entry_d s k L → OrdClockChoice (M:=M) w γ R U π s k) :
    ∃ O,Fn0_d F I O ∧ ∀ s v,Rd_entry_d s v O ↔ M.mem s F ∧ M.mem v I ∧ OrdPrefixOut (M:=M) w R U π L s v := by
  have get s k (sk : Rd_entry_d s k L) : OrdKnown (M:=M) w R U π s k :=
    (clockLaw s k sk).choose_spec.2.2.2.1
  obtainₛ (point) O,ofn,law := ⟪s ∈ F ↦ v ∈ I | OrdPrefixOut(w,R,U,π,L,s,v)⟫ using J
  case value =>
    intro s sf
    obtain ⟨n,nw,ns⟩ := (finite s).mp sf
    obtain ⟨k,kw,sk⟩ := clock.2.1 s sf
    obtain ⟨a,af,cut,_⟩ := ds_extend_l J Z hw nw ns dg
    have au := (runs a).mpr af
    have sa := (ds_restrict_iff_l J ns af.1).mp cut
    obtain ⟨b,br,ab⟩ := fn.2.1 a au
    have bf := (real.2 b).mp br
    obtain ⟨v,vf,vc,_⟩ := ds_prefix_l J Z hw bf kw
    have vb := (ds_restrict_iff_l J vf bf.1).mp vc
    refine ⟨v,(words v).mpr ⟨k,kw,vf⟩,⟨k,kw,sk,fn0_of_function_l K vf,a,au,sa,b,br,ab,vb⟩,?_⟩
    rintro q ⟨l,lw,sl,qf,a',a'u,sa',b',b'r,a'b',qb'⟩
    obtain rfl := (fn0_function_l K clock).1.2 s k l sk sl
    have eq := get s k sk a au a' a'u sa sa' b br b' b'r ab a'b'
    have q' := (fn0_function_l K qf)
    apply vf.1.1.eq_of_pairMember_iff Z.1 q'.1.1
    intro i x
    have up {r t} (sub : M.MemberSubset r t) (e : Rd_entry_d i x r) : Rd_entry_d i x t := by
      obtain ⟨r,pr,rr⟩ := e
      exact ⟨r,pr,sub r rr⟩
    refine ⟨fun ix=>?_,fun ix=>?_⟩
    · have ik := vf.input_mem_of_pairMember ix
      have xw := vf.output_mem_of_pairMember ix
      exact ((ds_restrict_iff_l J q' ((real.2 b').mp b'r).1).mpr qb').2 i x |>.mpr
        ⟨ik,(eq i ik x xw).mp (up vb ix)⟩
    · have ik := q'.input_mem_of_pairMember ix
      have xw := q'.output_mem_of_pairMember ix
      exact vc.2 i x |>.mpr ⟨ik,(eq i ik x xw).mpr (up qb' ix)⟩
  refine ⟨O,fn0_of_function_l K ofn,fun s v=>⟨?_,?_⟩⟩
  · intro sv
    exact ⟨((law s v).mp sv).1,ofn.output_mem_of_pairMember sv,((law s v).mp sv).2⟩
  · rintro ⟨sf,_,h⟩
    exact (law s v).mpr ⟨sf,h⟩

#print axioms common_prefix_eq
#print axioms clock_monotone
#print axioms continuous_prefix_known
#print axioms prefix_output_exists
end UltimateL.HODSeat.UBScaleSource
