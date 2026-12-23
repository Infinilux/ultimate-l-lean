import UltimateL_WoodinGHReadyResponses

/-! The program instructions can be tested by bounded formulas over the
selected level, even when neither the rank function nor its target is there. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {w R P C F η T S B β a b t u L H x y p q c X f g N z D E : M.Domain}


set_predicate GhLocalCompose / ghLocalCompose_m (w L p x) in M :=
  ⟪∀ i ∈ w, ∀ v ∈ w, rd_entry0_sat_l(i,v,x) ↔
    ∃ j ∈ w, rd_entry0_sat_l(i,j,L) ∧ rd_entry0_sat_l(j,v,p)⟫

theorem ghLocalCompose_delta {n} (w L p x : Term n) :
    (ghLocalCompose_m w L p x).IsDelta0 :=
  .forallMem _ (.forallMem _ (.iff (rd_entry0_delta_l ..) (.existsMem _
    (.conj (rd_entry0_delta_l ..) (rd_entry0_delta_l ..)))))

theorem gh_local_compose (real : Baire_d J w R) (fn : M.IsSetFunctionFromTo J L w w)
    (pr : M.mem p R) (xr : M.mem x R) :
    GhLocalCompose (M:=M) w L p x ↔ Re_d J L p x := by
  have xf := (real.2 x).mp xr
  have pf := (real.2 p).mp pr
  constructor
  · intro get
    refine ⟨xf.1.1,fun i v => ⟨?_,?_⟩⟩
    · intro iv
      obtain ⟨j,_,ij,jv⟩ := (get i (xf.input_mem_of_pairMember iv) v
        (xf.output_mem_of_pairMember iv)).mp iv
      exact ⟨j,ij,jv⟩
    · rintro ⟨j,ij,jv⟩
      exact (get i (fn.input_mem_of_pairMember ij) v (pf.output_mem_of_pairMember jv)).mpr
        ⟨j,fn.output_mem_of_pairMember ij,ij,jv⟩
  · intro get i _ v _
    exact (get.2 i v).trans ⟨fun ⟨j,ij,jv⟩ => ⟨j,fn.output_mem_of_pairMember ij,ij,jv⟩,
      fun ⟨j,_,ij,jv⟩ => ⟨j,ij,jv⟩⟩

set_predicate GhLocalSplit / ghLocalSplit_m (w L H p x y) in M :=
  ⟪GhLocalCompose(w,L,p,x) ∧ GhLocalCompose(w,H,p,y)⟫

theorem ghLocalSplit_delta {n} (w L H p x y : Term n) :
    (ghLocalSplit_m w L H p x y).IsDelta0 :=
  .conj (ghLocalCompose_delta ..) (ghLocalCompose_delta ..)

theorem gh_local_split (real : Baire_d J w R) (digits : GhDigits Z w L H)
    (pr : M.mem p R) (xr : M.mem x R) (yr : M.mem y R) :
    GhLocalSplit (M:=M) w L H p x y ↔ GhSplit Z w p x y := by
  apply (and_congr (gh_local_compose Z real digits.1 pr xr)
    (gh_local_compose Z real digits.2.1 pr yr)).trans
  refine ⟨fun h => ⟨L,H,digits,h⟩,?_⟩
  rintro ⟨_,_,d,h⟩
  obtain ⟨rfl,rfl⟩ := gh_digits_eq Z real.1 digits d
  exact h

set_predicate GhLocalTag / ghLocalTag_m (w R L H a p x q) in M :=
  ⟪∃ h ∈ R, GhLocalSplit(w,L,H,p,a,h) ∧ GhLocalSplit(w,L,H,h,x,q)⟫

theorem ghLocalTag_delta {n} (w R L H a p x q : Term n) :
    (ghLocalTag_m w R L H a p x q).IsDelta0 :=
  .existsMem _ (.conj (ghLocalSplit_delta ..) (ghLocalSplit_delta ..))

theorem gh_local_tag (real : Baire_d J w R) (digits : GhDigits Z w L H)
    (ar : M.mem a R) (pr : M.mem p R) (xr : M.mem x R) (qr : M.mem q R) :
    GhLocalTag (M:=M) w R L H a p x q ↔ GhTagPair Z w R a p x q :=
  exists_congr fun _ => and_congr_right fun hr => and_congr
    (gh_local_split Z real digits pr ar hr) (gh_local_split Z real digits hr xr qr)

set_predicate GhLocalRun / ghLocalRun_m (X P c x y) in M :=
  ⟪∃ q ∈ X, kpair0_sat_l(q,c,x) ∧ rd_entry0_sat_l(q,y,P)⟫

theorem ghLocalRun_delta {n} (X P c x y : Term n) :
    (ghLocalRun_m X P c x y).IsDelta0 :=
  .existsMem _ (.conj (kpair0_delta_l ..) (rd_entry0_delta_l ..))

omit Z in
theorem gh_local_run (prod : ∀ p, M.mem p X ↔ ∃ i j, M.mem i R ∧ M.mem j R ∧ KPair_d M p i j)
    (cr : M.mem c R) (xr : M.mem x R) :
    GhLocalRun (M:=M) X P c x y ↔ GhRun (M:=M) P c x y :=
  ⟨fun ⟨q,_,pair,h⟩ => ⟨q,pair,h⟩,
    fun ⟨q,pair,h⟩ => ⟨q,(prod q).mpr ⟨c,x,cr,xr,pair⟩,pair,h⟩⟩

set_predicate GhLocalCall / ghLocalCall_m (w R L H X P t c v q) in M :=
  ⟪∃ u ∈ R, GhLocalTag(w,R,L,H,t,u,c,v) ∧ GhLocalRun(X,P,c,u,q)⟫

theorem ghLocalCall_delta {n} (w R L H X P t c v q : Term n) :
    (ghLocalCall_m w R L H X P t c v q).IsDelta0 :=
  .existsMem _ (.conj (ghLocalTag_delta ..) (ghLocalRun_delta ..))

theorem gh_local_call (real : Baire_d J w R) (digits : GhDigits Z w L H)
    (prod : ∀ p, M.mem p X ↔ ∃ i j, M.mem i R ∧ M.mem j R ∧ KPair_d M p i j)
    (tr : M.mem t R) (cr : M.mem c R) (xr : M.mem x R) :
    GhLocalCall (M:=M) w R L H X P t c x q ↔ GhCall Z w R P t c x q :=
  exists_congr fun _ => and_congr_right fun ur => and_congr
    (gh_local_tag Z real digits tr ur cr xr) (gh_local_run prod cr ur)

#print axioms gh_local_call
end UltimateL.Intro.RankMarker
