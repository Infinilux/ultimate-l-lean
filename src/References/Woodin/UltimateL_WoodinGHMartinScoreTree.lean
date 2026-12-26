import UltimateL_WoodinGHMartinConstantPullback
import UltimateL_WoodinGHSemiscale
import UltimateL_WoodinGHMartinLexDual

/-! The Martin--Steel positive score tree on the actual score alphabet.
A node is a simultaneous prefix of a good strategy and its *own* score
vector. The reverse projection uses internal countable real choice, not
a choice of all witnesses or an external-sequence closure hypothesis. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

structure GhMSScoreTree (w C η Y P F T : M.Domain) : Prop where
  alphabet : M.IsCartesianProduct J P w η
  words : Fseq_space_d J w P F
  tree : Tree_d F T
  fiber : ∀ n s v, M.mem n w → Fn0_d n w s → Fn0_d n η v →
    ((∃ b, M.mem b T ∧ Fn0_d n P b ∧ Td_zip_d s v b) ↔
      ∃ c, M.mem c C ∧ ∃ y, Rd_entry_d c y Y ∧ M.MemberSubset s c ∧ M.MemberSubset v y)
  projection : ∀ c, Fn0_d w w c → (Tp_projection_d J w w P F T c ↔ M.mem c C)

set_option maxHeartbeats 2600000 in
theorem gh_ms_score_tree {w R C η W Y : M.Domain} (real : Baire_d J w R)
    (choice : Rcc_d J w R) (sub : M.MemberSubset C R) (graph : Fn0_d C W Y)
    (typed : ∀ c y, Rd_entry_d c y Y → Fn0_d w η y) (limit : ScaleLimitLaw w η C Y) :
    ∃ P F T, GhMSScoreTree Z w C η Y P F T := by
  have hw := real.1
  obtainₛ P,pair := ⟪w × η⟫ using J
  obtain ⟨F,space⟩ := ZF.fseq_space_exists_l J Z hw P
  obtain ⟨D,df⟩ := ZF.exists_functionSpace Z J w P
  obtainₛ V,vr := ⟪C ∪ D⟫
  obtainₛ L,_rel,read := ⟪c,b ∈ V | c ∈ C ∧ b ∈ D ∧
    ∃ y, rd_entry0_sat_l(c,y,Y) ∧ Td_zip_d(c,y,b)⟫ using J
  have decode c b (cb : Rd_entry_d c b L) := ((read c b).mp cb).2.2
  have code {c b y} (cC : M.mem c C) (bf : Fn0_d w P b) (cy : Rd_entry_d c y Y)
      (zip : Td_zip_d c y b) : Rd_entry_d c b L :=
    (read c b).mpr ⟨(vr c).mpr (.inl cC),(vr b).mpr (.inr ((df b).mpr (fn0_function_l K bf))),
      cC,(df b).mpr (fn0_function_l K bf),y,cy,zip⟩
  obtain ⟨T,tree,nodes⟩ := gh_norm_tree Z F L
  have sec n s v (nw : M.mem n w) (sf : Fn0_d n w s) (vf : Fn0_d n η v) :
      (∃ b, M.mem b T ∧ Fn0_d n P b ∧ Td_zip_d s v b) ↔
        ∃ c, M.mem c C ∧ ∃ y, Rd_entry_d c y Y ∧ M.MemberSubset s c ∧ M.MemberSubset v y := by
    constructor
    · rintro ⟨b,bT,bf,z⟩
      obtain ⟨_,c,d,cd,bd⟩ := (nodes b).mp bT
      obtain ⟨cC,_,y,cy,zip⟩ := decode c d cd
      exact ⟨c,cC,y,cy,(Td_zip_d.subset_l Z sf vf bf z zip).mp bd⟩
    · rintro ⟨c,cC,y,cy,sc,vy⟩
      obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair
        (fn0_of_function_l K ((real.2 c).mp (sub c cC))) (typed c y cy)
      obtain ⟨a,af,z⟩ := td_zip_exists_l Z pair sf vf
      exact ⟨a,(nodes a).mpr ⟨(space a).mpr ⟨n,nw,fn0_function_l K af⟩,
        c,b,code cC bf cy zip,(Td_zip_d.subset_l Z sf vf af z zip).mpr ⟨sc,vy⟩⟩,af,z⟩
  refine ⟨P,F,T,pair,space,tree,sec,?_⟩
  intro x xf
  constructor
  · intro hit
    obtain ⟨h,b,hf,bf,zip,branch⟩ := (tp_zip_branch_l Z pair xf).mp hit
    obtainₛ U,ur := ⟪w ∪ R⟫
    obtainₛ A,_ar,near := ⟪n,c ∈ U | c ∈ C ∧ ∃ q, rd_entry0_sat_l(c,q,L) ∧
      ∀ i ∈ n, ∀ p, rd_entry0_sat_l(i,p,b) → rd_entry0_sat_l(i,p,q)⟫ using J
    have total (n) (nw : M.mem n w) : ∃ c, M.mem c R ∧ Rd_entry_d n c A := by
      obtain ⟨s,sf,cut,_⟩ := ds_prefix_l J Z hw (fn0_function_l K bf) nw
      have sb := (ds_restrict_iff_l J sf (fn0_function_l K bf).1).mp cut
      obtain ⟨_,c,q,cq,sq⟩ := (nodes s).mp (branch s ((space s).mpr ⟨n,nw,sf⟩) sb)
      have cC := (decode c q cq).1
      exact ⟨c,sub c cC,(near n c).mpr ⟨(ur n).mpr (.inl nw),(ur c).mpr (.inr (sub c cC)),cC,q,cq,
        fun i hi p ip => by
          obtain ⟨d,dp,ds⟩ := (cut.2 i p).mpr ⟨hi,ip⟩
          exact ⟨d,dp,sq d ds⟩⟩⟩
    obtain ⟨a,af,av⟩ := choice w A (fun _ => id) total
    have ar : M.IsSetFunctionFromTo J a w C := ⟨af.1,af.2.1,fun n nw => by
      obtain ⟨c,_,nc⟩ := af.2.2 n nw
      exact ⟨c,((near n c).mp (av n c nc)).2.2.1,nc⟩⟩
    apply limit x h a xf hf (fn0_of_function_l K ar)
    intro n _ c nc
    obtain ⟨_,_,_,q,cq,agree⟩ := (near n c).mp (av n c nc)
    obtain ⟨_,_,y,cy,cz⟩ := decode c q cq
    refine ⟨y,cy,fun i hi p v ip iv => ?_⟩
    obtain ⟨z,pz⟩ := J.total p v
    obtain ⟨p',v',ip',iv',pz'⟩ := (cz i z).mp (agree i hi z ((zip i z).mpr ⟨p,v,ip,iv,pz⟩))
    obtain ⟨rfl,rfl⟩ := J.injective pz pz'
    exact ⟨ip',iv'⟩
  · intro xc
    obtain ⟨y,_,xy⟩ := graph.2.1 x xc
    have yf := typed x y xy
    obtain ⟨b,bf,zip⟩ := td_zip_exists_l Z pair xf yf
    exact (tp_zip_branch_l Z pair xf).mpr ⟨y,b,yf,bf,zip,fun s sf sb =>
      (nodes s).mpr ⟨sf,x,b,code xc bf xy zip,sb⟩⟩

#print axioms gh_ms_score_tree
end UltimateL.Intro.RankMarker
