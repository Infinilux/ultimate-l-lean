import UBPointedInput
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

/-- Every actual finite initial segment of a following play, with
the fixed strategy-code subsequence on I's input, still has
cofinally many winning responses. -/
theorem vp_pointed_response_cylinder {w R S B T L H σ z x r n b : M.Domain}
    (real : Baire_d J w R) (space : Fseq_space_d J w w T)
    (clock : Turns Z w L H)
    (uniform : ∀ y A (seed : Seed (M:=M) S y A),
      let W := la_model_zf_l A Z seed.transitive
      ∃ v l h : (relativeModel Z A).Domain,
        v.val=w ∧ l.val=L ∧ h.val=H ∧ Turns W v l h)
    (σf : M.IsSetFunctionFromTo J σ T w)
    (win : ∀ p,M.mem p R → Gm_follows_d J false w σ p → RelGoodResponse Z R S B L H p)
    (zr : M.mem z R) (xr : M.mem x R) (rr : M.mem r R)
    (rx : Re_d J L r x) (rf : Gm_follows_d J false w σ r)
    (fixed : Re_d J L x z) (nw : M.mem n w) (br : M.mem b R) :
    ∃ p a y,M.mem p R ∧ M.mem a R ∧ M.mem y R ∧
      Gm_follows_d J false w σ p ∧ Re_d J L p a ∧ Re_d J H p y ∧
      Re_d J L a z ∧ M.mem y B ∧ RelLe (M:=M) S b y ∧
      ∀ i,M.mem i n → ∀ q,Rd_entry_d i q p ↔ Rd_entry_d i q r := by
  obtain ⟨a,ar,az,ba,agree⟩ := vp_pointed_input_above Z real clock uniform zr xr br fixed nw
  have af := (real.2 a).mp ar
  obtain ⟨t,tf,tl,_⟩ := clock.join af af
  obtain ⟨p,pf,follow,opp⟩ := battle Z false real.1 space σf tf
  have pr := (real.2 p).mpr pf
  obtain ⟨a',ar',y,yr,yB,pa',py,ay⟩ := win p pr follow
  have pa : Re_d J L p a := by
    refine restrict_by (Z:=Z) clock.left.1 pf af ?_
    intro i j q ij iq
    obtain ⟨k,ik,kq⟩ := (tl.2 i q).mp iq
    obtain rfl := clock.left.1.1.2 i j k ij ik
    exact opp j (clock.left.1.output_mem_of_pairMember ij) (clock.even i j ij) q kq
  have ea := re_unique_l J Z.1 pa' pa
  subst a'
  have ev i (in' : M.mem i n) (even : Gm_turn_d J true w i) u v
      (iu : Rd_entry_d i u p) (iv : Rd_entry_d i v r) : u=v := by
    obtain ⟨j,jw,ji⟩ := clock.cover i ((real.1.isOrdinal K).transitive n nw i in')
    rcases ji with le|ri
    · have jn : M.mem j n := (clock.lowL j i le).elim (fun eq=>eq.symm ▸ in')
        (fun ji=>(real.1.members_areOrdinals K n nw).transitive i in' j ji)
      have ja := (pa.2 j u).mpr ⟨i,le,iu⟩
      have jx := (rx.2 j v).mpr ⟨i,le,iv⟩
      exact ((real.2 x).mp xr).1.2 j u v ((agree j jn u).mp ja) jx
    · exact (clock.odd j i ri even).elim
  have eq := vp_follows_prefix_agree Z real.1 nw σf pf ((real.2 r).mp rr) follow rf ev
  refine ⟨p,a,y,pr,ar,yr,follow,pa,py,az,yB,rel_le_trans Z ba ay,fun i in' q=>⟨?_,?_⟩⟩
  · intro ip
    obtain ⟨v,_,iv⟩ := ((real.2 r).mp rr).2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact (eq i in' q v ip iv).symm ▸ iv
  · intro ir
    obtain ⟨v,_,iv⟩ := pf.2.2 i ((real.1.isOrdinal K).transitive n nw i in')
    exact eq i in' v q iv ir ▸ iv

set_predicate VpFiniteBound / vpFiniteBound_m (w f n) in M :=
  ⟪∃ m ∈ w,∀ i ∈ n,∀ j, rd_entry0_sat_l(i,j,f) → j ∈ m⟫

theorem vp_finite_range_bound {w f : M.Domain} (hw : M.IsOmega w)
    (ff : M.IsSetFunctionFromTo J f w w) :
    ∀ n,M.mem n w → VpFiniteBound (M:=M) w f n := by
  apply hw.induction (fun n=>VpFiniteBound (M:=M) w f n)
  · obtainₛ A,ar := ⟪n ∈ w | VpFiniteBound(w,f,n)⟫
    exact ⟨A,ar⟩
  · intro o eo
    obtain ⟨m,_,mw⟩ := hw.1.1
    exact ⟨m,mw,fun i io=>(eo i io).elim⟩
  · intro n nw ih k sk
    obtain ⟨m,mw,mf⟩ := ih
    obtain ⟨j,jw,nj⟩ := ff.2.2 n nw
    have choose : ∃ l,M.mem l w ∧ (l=m ∨ M.mem m l) ∧ M.mem j l := by
      rcases KP.ordinal_trichotomy_l K ((hw.isOrdinal K).mem mw) ((hw.isOrdinal K).mem jw) with eq|lt|gt
      · obtain ⟨l,sl,lw⟩ := hw.1.2 m mw
        exact ⟨l,lw,.inr sl.predecessor_mem,eq ▸ sl.predecessor_mem⟩
      · obtain ⟨l,sl,lw⟩ := hw.1.2 j jw
        exact ⟨l,lw,.inr ((sl m).mpr (.inl lt)),sl.predecessor_mem⟩
      · exact ⟨m,mw,.inl rfl,gt⟩
    obtain ⟨l,lw,ml,jl⟩ := choose
    refine ⟨l,lw,fun i ik a ia=>?_⟩
    rcases (sk i).mp ik with in'|eq
    · exact ml.elim (fun eq=>eq ▸ mf i in' a ia) (fun ml=>(hw.members_areOrdinals K l lw).transitive m ml a (mf i in' a ia))
    · have ie := Z.1.eq_of_same_members i n eq
      subst i
      exact ff.1.2 n j a nj ia ▸ jl

#print axioms vp_pointed_response_cylinder
#print axioms vp_finite_range_bound
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
