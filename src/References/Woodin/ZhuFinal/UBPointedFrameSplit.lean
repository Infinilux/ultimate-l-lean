import UBPointedFrameTree
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
set_option maxHeartbeats 1800000

theorem vp_two_clock_bound {w L H m : M.Domain} (clock : Turns Z w L H)
    (mw : M.mem m w) : ∃ n,M.mem n w ∧
      (∀ i,M.mem i m → ∀ j,Rd_entry_d i j L → M.mem j n) ∧
      (∀ i,M.mem i m → ∀ j,Rd_entry_d i j H → M.mem j n) := by
  obtain ⟨n,nw,hl⟩ := vp_finite_range_bound Z clock.hw clock.left.1 m mw
  obtain ⟨p,pw,hr⟩ := vp_finite_range_bound Z clock.hw clock.right.1 m mw
  rcases KP.ordinal_trichotomy_l K ((clock.hw.isOrdinal K).mem nw) ((clock.hw.isOrdinal K).mem pw) with eq|lt|gt
  · exact ⟨n,nw,hl,eq.symm ▸ hr⟩
  · exact ⟨p,pw,fun i im j ij=>(clock.hw.members_areOrdinals K p pw).transitive n lt j (hl i im j ij),hr⟩
  · exact ⟨n,nw,hl,fun i im j ij=>(clock.hw.members_areOrdinals K n nw).transitive p gt j (hr i im j ij)⟩

theorem vp_frame_sub_transfer {w R L H N m n a t t' r r' x x' y y' : M.Domain}
    (real : Baire_d J w R) (clock : Turns Z w L H) (np : Npair_d J w N)
    (af : M.IsSetFunctionFromTo J a m w)
    (hl : ∀ i,M.mem i m → ∀ j,Rd_entry_d i j L → M.mem j n)
    (hr : ∀ i,M.mem i m → ∀ j,Rd_entry_d i j H → M.mem j n)
    (rx : Re_d J L r x) (ry : Re_d J H r y) (rx' : Re_d J L r' x') (ry' : Re_d J H r' y')
    (rp : Rp_d J N y x t) (rp' : Rp_d J N y' x' t')
    (same : ∀ i,M.mem i n → ∀ q,Rd_entry_d i q r ↔ Rd_entry_d i q r')
    (at' : M.MemberSubset a t) : M.MemberSubset a t' := by
  -- Keep the existing public parameter for compatibility.
  have _ := clock
  have _ := np
  have _ := real
  intro p pa
  obtain ⟨i,im,v,vw,ip⟩ := (fn0_of_function_l K af).1 p pa
  have pv : Rd_entry_d i v t := ⟨p,ip,at' p pa⟩
  obtain ⟨u,b,iu,ib,code⟩ := (rp.2 i v).mp pv
  obtain ⟨j,ij,ju⟩ := (ry.2 i u).mp iu
  obtain ⟨k,ik,kb⟩ := (rx.2 i b).mp ib
  have jy := (ry'.2 i u).mpr ⟨j,ij,(same j (hr i im j ij) u).mp ju⟩
  have kx := (rx'.2 i b).mpr ⟨k,ik,(same k (hl i im k ik) b).mp kb⟩
  obtain ⟨s,sv,st⟩ := (rp'.2 i v).mpr ⟨u,b,jy,kx,code⟩
  exact (kpair_unique_l M Z.1 sv ip) ▸ st

/-- Every actual node of the frame tree has incompatible output
extensions: a cofinal response above a real outside the old degree
changes the output while preserving the entire finite paired prefix. -/
theorem vp_pointed_frame_split {w R S B T L H σ z N U : M.Domain}
    (real : Baire_d J w R) (ad : AD_d J)
    (sord : ∀ q,M.mem q S → M.IsOrdinal q)
    (space : Fseq_space_d J w w T) (clock : Turns Z w L H) (np : Npair_d J w N)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (σf : M.IsSetFunctionFromTo J σ T w)
    (win : ∀ p,M.mem p R → Gm_follows_d J false w σ p → RelGoodResponse Z R S B L H p)
    (law : ∀ a,M.mem a U ↔ M.mem a T ∧ VpPointedNode Z w R L H σ z N a) :
    ∀ a,M.mem a U → Sp_d J w N U a := by
  intro a au
  obtain ⟨af,r,x,y,t,fr,rp,at'⟩ := (law a).mp au
  obtain ⟨m,mw,af⟩ := (space a).mp af
  obtain ⟨rr,xr,yr,fol,rx,ry,xz⟩ := fr
  have zr := (real.2 z).mpr (by
    obtain ⟨v,vf,vx⟩ := re_exists_l J Z clock.left.1 ((real.2 x).mp xr)
    exact (re_unique_l J Z.1 vx xz) ▸ vf)
  obtain ⟨b,br,missing⟩ := relative_degree_not_top Z real ad yr sord
  obtain ⟨n,nw,hl,hr⟩ := vp_two_clock_bound Z clock mw
  obtain ⟨r',x',y',rr',xr',yr',fol',rx',ry',xz',_,by',same⟩ :=
    vp_pointed_response_cylinder Z real space clock uniform σf win zr xr rr rx fol xz nw br
  have neq : y ≠ y' := fun eq=>missing (eq.symm ▸ by')
  obtain ⟨t',tf',rp'⟩ := rp_exists_l J Z np ((real.2 y').mp yr') ((real.2 x').mp xr')
  have tf := rp_type_l J Z np ((real.2 y).mp yr) ((real.2 x).mp xr) rp
  have b1 : Branch_d T U t := by
    intro s st sub
    exact (law s).mpr ⟨st,r,x,y,t,⟨rr,xr,yr,fol,rx,ry,xz⟩,rp,sub⟩
  have b2 : Branch_d T U t' := by
    intro s st sub
    exact (law s).mpr ⟨st,r',x',y',t',⟨rr',xr',yr',fol',rx',ry',xz'⟩,rp',sub⟩
  have at'' := vp_frame_sub_transfer Z real clock np af hl hr rx ry rx' ry' rp rp' (fun i in' q=>(same i in' q).symm) at'
  exact sp_of_two_l J Z real space np ((space a).mpr ⟨m,mw,af⟩) yr yr'
    ⟨x,t,xr,(real.2 t).mpr tf,rp,b1,at'⟩
    ⟨x',t',xr',(real.2 t').mpr tf',rp',b2,at''⟩ neq

#print axioms vp_pointed_frame_split
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
