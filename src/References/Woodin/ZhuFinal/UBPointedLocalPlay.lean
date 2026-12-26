import UBPointedLocalInput
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M N : Structure.{0}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l (ZF.modelsKP W)
local_alias "K0" => ZF.modelsKP W
set_option maxHeartbeats 2000000

/-- A genuine local following play reproduces any finite ambient
game history, respecting the fixed literal input row. -/
theorem vp_local_play (e : FullMap N M) {w R0 F L H z σ : N.Domain}
    {R r x y n : M.Domain}
    (real : Baire_d J (e.map w) R) (r0 : Baire_d I w R0)
    (clock : Turns W w L H) (space : Fseq_space_d I w w F)
    (σf : N.IsSetFunctionFromTo I σ F w) (zr : N.mem z R0)
    (frame : VpPointedFrame Z (e.map w) R (e.map L) (e.map H) (e.map σ) (e.map z) r x y)
    (nw : M.mem n (e.map w)) :
    ∃ p a b,VpPointedFrame W w R0 L H σ z p a b ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q r ↔ Rd_entry_d i q (e.map p) := by
  obtain ⟨rr,xr,yr,follow,rx,ry,fixed⟩ := frame
  have bc := turns_image Z W e clock
  obtain ⟨a,af,az,agree⟩ := vp_local_input Z W e clock ((r0.2 z).mp zr) ((real.2 x).mp xr) fixed nw
  obtain ⟨t,tf,tl,_⟩ := clock.join af af
  obtain ⟨p,pf,follow0,opp⟩ := battle W false clock.hw space σf tf
  have pa : Re_d I L p a := by
    refine restrict_by (Z:=W) clock.left.1 pf af ?_
    intro i j q ij iq
    obtain ⟨k,ik,kq⟩ := (tl.2 i q).mp iq
    obtain rfl := clock.left.1.1.2 i j k ij ik
    exact opp j (clock.left.1.output_mem_of_pairMember ij) (clock.even i j ij) q kq
  obtain ⟨b,bf,pb⟩ := re_exists_l I W clock.right.1 pf
  have ebf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full σf
  have epf := image_function_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full pf
  have epfollow := follows_image Z W e clock.hw pf follow0
  have epa := re_image Z W e clock.left.1 pf pa
  have each i (in' : M.mem i n) (even : Gm_turn_d J true (e.map w) i) u v
      (iu : Rd_entry_d i u (e.map p)) (iv : Rd_entry_d i v r) : u=v := by
    obtain ⟨j,jw,ji⟩ := bc.cover i ((real.1.isOrdinal K).transitive n nw i in')
    rcases ji with le|ri
    · have jn : M.mem j n := (bc.lowL j i le).elim (fun eq=>eq.symm ▸ in')
        (fun ji=>(real.1.members_areOrdinals K n nw).transitive i in' j ji)
      have ja := (epa.2 j u).mpr ⟨i,le,iu⟩
      have jx := (rx.2 j v).mpr ⟨i,le,iv⟩
      exact ((real.2 x).mp xr).1.2 j u v ((agree j jn u).mp ja) jx
    · exact (bc.odd j i ri even).elim
  have eq := vp_follows_prefix_agree Z real.1 nw ebf epf ((real.2 r).mp rr) epfollow follow each
  refine ⟨p,a,b,⟨(r0.2 p).mpr pf,(r0.2 a).mpr af,(r0.2 b).mpr bf,follow0,pa,pb,az⟩,
    fun i in' q=>⟨?_,?_⟩⟩
  · intro ir
    obtain ⟨v,_,iv⟩ := epf.2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact eq i in' v q iv ir ▸ iv
  · intro ip
    obtain ⟨v,_,iv⟩ := ((real.2 r).mp rr).2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact (eq i in' q v ip iv).symm ▸ iv

/-- The local natural pairing map has the same pairing law in the
ambient model, because the map is full and ω is preserved. -/
theorem vp_npair_image (e : FullMap N M) {w P : N.Domain}
    (np : Npair_d I w P) : Npair_d J (e.map w) (e.map P) := by
  obtain ⟨A,prod,bj⟩ := np
  have inj := image_injection_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full bj.1
  have prod' : M.IsCartesianProduct J (e.map A) (e.map w) (e.map w) := by
    intro p
    constructor
    · intro pa
      obtain ⟨q,qa,rfl⟩ := (e.full A p).mp pa
      obtain ⟨a,aw,b,bw,ab⟩ := (prod q).mp qa
      exact ⟨e.map a,e.mem.mpr aw,e.map b,e.mem.mpr bw,image_kpair_l e.map e.full ab⟩
    · rintro ⟨a,aw,b,bw,ab⟩
      obtain ⟨a0,aa,rfl⟩ := (e.full w a).mp aw
      obtain ⟨b0,bb,rfl⟩ := (e.full w b).mp bw
      -- Choose a Kuratowski pair, not just an unordered pair.
      obtain ⟨s,sp⟩ := I.total a0 b0
      have eq : e.map s=p := kpair_unique_l M Z.1 (image_kpair_l e.map e.full sp) ab
      exact eq ▸ e.mem.mpr ((prod s).mpr ⟨a0,aa,b0,bb,sp⟩)
  refine ⟨e.map A,prod',inj,fun v vw=>?_⟩
  obtain ⟨v0,v0w,rfl⟩ := (e.full w v).mp vw
  obtain ⟨p,pa,pv⟩ := bj.2 v0 v0w
  exact ⟨e.map p,e.mem.mpr pa,(image_entry_iff_l e.map e.inj e.full (KP.exists_pair K0) Z.1 p v0 P).mp pv⟩

#print axioms vp_local_play
#print axioms vp_npair_image
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
