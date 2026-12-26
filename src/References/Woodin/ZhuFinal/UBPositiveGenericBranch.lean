import UBPositiveGenericPrefix
namespace UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Intro UltimateL.Intro.RankMarker UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded UltimateL.Sealing.Reduction InnerModel.Relative Pmax
open YesMetaZFC.Model.Forcing.Internal UltimateL.Sealing
open UltimateL.HODSeat.RelativeDegree UltimateL.HODSeat.RelativeDegree.Vopenka
open UltimateL.RouteCol
variable {M E : Structure.{0}} (Z : M.Models ZF) (ZE : E.Models ZF)
local_alias "J" => kp_pair_l (ZF.modelsKP Z)
local_alias "K" => ZF.modelsKP Z
local_alias "JE" => kp_pair_l (ZF.modelsKP ZE)
local_alias "KE" => ZF.modelsKP ZE
set_option maxHeartbeats 2000000

/-- For EVERY old tree T, the actual added real is a branch of the
image tree iff the true positive generic contains a condition whose
old reals are all branches. This uses countable prefix capture, not
the false assumption that check([T]) is the new branch set. -/
theorem vp_generic_branch_iff (e : FullMap M E) {w R S F P L idx T B : M.Domain} {H r : E.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : Fseq_space_d J w w F) (num : Gs_number_d J w F idx)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (order : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (rf : E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x)
    (body : VpBody (M:=M) R F T B) :
    Branch_d (e.map F) (e.map T) r ↔ ∃ p,E.mem (e.map p) H ∧ M.MemberSubset p B := by
  constructor
  · intro branch
    rcases positive_generic_decides Z real pc order gen (A:=B) with yes|no
    · exact yes
    · obtain ⟨p,ph,no⟩ := no
      obtainₛ A,ar := ⟪s ∈ F | s ∉ T⟫
      have cover x (xp : M.mem x p) : ∃ s,M.mem s A ∧ M.MemberSubset s x := by
        have xr := ((pc p).mp (gen.proper p ph).1).1 x xp
        apply Classical.byContradiction
        intro fail
        have br : Branch_d F T x := fun s sf sx=>Classical.byContradiction fun st=>
          fail ⟨s,(ar s).mpr ⟨sf,st⟩,sx⟩
        exact no x xp ((body x).mpr ⟨xr,br⟩)
      obtain ⟨s,sa,q,qh,common⟩ := vp_generic_prefix Z real ad dc num (fun s sa=>((ar s).mp sa).1)
        pc order gen ph cover
      obtain ⟨sf,st⟩ := (ar s).mp sa
      obtain ⟨n,nw,sfn⟩ := (space s).mp sf
      have sr := vp_prefix_of_generic_real Z ZE e read real.1 nw sfn qh common
      exact (st (e.mem.mp (branch (e.map s) (e.mem.mpr sf) sr))).elim
  · rintro ⟨p,ph,pb⟩
    intro s sf sr
    obtain ⟨s0,s0f,es⟩ := (e.full F s).mp sf
    subst s
    obtain ⟨n,nw,sf⟩ := (space s0).mp s0f
    obtainₛ A,ar := ⟪s ∈ F | fn0_sat_l(n,w,s)⟫
    have cover x (xp : M.mem x p) : ∃ s,M.mem s A ∧ M.MemberSubset s x := by
      have xr := ((pc p).mp (gen.proper p ph).1).1 x xp
      have xf := (real.2 x).mp xr
      obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z real.1 xf nw
      exact ⟨s,(ar s).mpr ⟨(space s).mpr ⟨n,nw,sf⟩,fn0_of_function_l K sf⟩,
        (ds_restrict_iff_l J sf xf.1).mp cut⟩
    obtain ⟨t,ta,q,qh,common⟩ := vp_generic_prefix Z real ad dc num
      (fun s sa=>((ar s).mp sa).1) pc order gen ph cover
    have tf := fn0_function_l K ((ar t).mp ta).2
    have tr := vp_prefix_of_generic_real Z ZE e read real.1 nw tf qh common
    have esfn := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full sf
    have etfn := image_function_l (hEN:=ZE.1) (hPN:=KP.exists_pair KE) e.map e.inj e.full tf
    have eq := ((ds_restrict_iff_l JE esfn rf.1).mpr sr).eq ZE.1 ((ds_restrict_iff_l JE etfn rf.1).mpr tr)
    obtain ⟨u,uh,up,uq⟩ := gen.directed p q ph qh
    obtain ⟨z,_,zw⟩ := real.1.1.1
    obtain ⟨c,cf,_⟩ := fn0_constant_l K (A:=w) zw
    obtain ⟨x,xr,xu,_⟩ := ((pc u).mp (gen.proper u uh).1).2 c ((real.2 c).mpr (fn0_function_l K cf))
    have xB := pb x (((order u p).mp up).2.2 x xu)
    have ts := common x (((order u q).mp uq).2.2 x xu)
    have tT := ((body x).mp xB).2 t ((ar t).mp ta).1 ts
    exact eq.symm ▸ e.mem.mpr tT

/-- For a generic through the pointed-tree poset, the actual real
recovers exactly its original tree filter. -/
theorem vp_pointed_filter_read (e : FullMap M E)
    {w R S F P L idx Q N k : M.Domain} {G H r : E.Domain}
    (real : Baire_d J w R) (ad : AD_d J) (dc : Dc_d J w)
    (space : Fseq_space_d J w w F) (num : Gs_number_d J w F idx)
    (pc : ∀ p,M.mem p P ↔ M.MemberSubset p R ∧ RelPositive R S p)
    (po : ∀ p q,Rd_entry_d p q L ↔ M.mem p P ∧ M.mem q P ∧ M.MemberSubset p q)
    (qo : ∀ p q,Rd_entry_d p q N ↔ M.mem p Q ∧ M.mem q Q ∧ M.MemberSubset p q)
    (kf : M.IsSetFunctionFromTo J k Q P)
    (bodies : ∀ t p,Rd_entry_d t p k → VpBody (M:=M) R F t p)
    (refl : ∀ t u p q,Rd_entry_d t p k → Rd_entry_d u q k →
      (M.MemberSubset t u ↔ M.MemberSubset p q))
    (gt : Generic_d M Q N Q (fun t=>E.mem (e.map t) G))
    (hg : ∀ p,E.mem (e.map p) H ↔ M.mem p P ∧ ∃ t b,E.mem (e.map t) G ∧ Rd_entry_d t b k ∧ M.MemberSubset b p)
    (gen : Generic_d M P L P (fun p=>E.mem (e.map p) H))
    (rf : E.IsSetFunctionFromTo JE r (e.map w) (e.map w))
    (read : ∀ n v,Rd_entry_d (e.map n) (e.map v) r ↔ M.mem n w ∧
      ∃ p,E.mem (e.map p) H ∧ ∀ x,M.mem x p → Rd_entry_d n v x) :
    ∀ t,M.mem t Q → (E.mem (e.map t) G ↔ Branch_d (e.map F) (e.map t) r) := by
  intro t tq
  obtain ⟨b,bP,tb⟩ := kf.2.2 t tq
  have iff' := vp_generic_branch_iff Z ZE e real ad dc space num pc po gen rf read (bodies t b tb)
  refine Iff.trans ?_ iff'.symm
  constructor
  · intro tg
    exact ⟨b,(hg b).mpr ⟨bP,t,b,tg,tb,fun _ h=>h⟩,fun _ h=>h⟩
  · rintro ⟨p,ph,pb⟩
    obtain ⟨_,u,c,ug,uc,cp⟩ := (hg p).mp ph
    have ct := (refl u t c b uc tb).mpr
      (fun x xc=>pb x (cp x xc))
    exact gt.upward u t ug tq ((qo u t).mpr ⟨(gt.proper u ug).1,tq,ct⟩)

#print axioms vp_generic_branch_iff
#print axioms vp_pointed_filter_read
end UltimateL.HODSeat.RelativeDegree.Vopenka.Strong
