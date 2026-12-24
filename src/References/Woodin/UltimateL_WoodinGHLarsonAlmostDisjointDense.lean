import UltimateL_WoodinGHLarsonAlmostDisjointReadout
import YesMetaZFC.SetTheory.Card.FiniteImage

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Pmax Pmax.Prep
open YesMetaZFC.Model.Forcing.Internal
universe u
variable {M : Structure.{u}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

private set_predicate GhLarsonADIntersectionBound / ghLarsonADIntersectionBound_m (w T z j b) in M :=
  ⟪b ∈ w ∧ ∃ t, rd_entry0_sat_l(j,t,T) ∧ ∀ m ∈ z, m ∈ t → m ∈ b⟫

include Z in
/-- A finite collection of avoidance constraints in the model can be
bounded simultaneously. Choose the least natural bound at each
coordinate, then bound their actual finite image. -/
theorem gh_larson_ad_gap {w κ Y T F i z n : M.Domain}
    (hw : M.IsOmega w) (fn : Fn0_d κ Y T) (rows : Co_ad_rows_d w T)
    (fp : Finite_d J w F) (sub : M.MemberSubset F κ)
    (iz : Rd_entry_d i z T) (ni : ¬ M.mem i F) (nw : M.mem n w) :
    ∃ m, M.mem m w ∧ M.mem m z ∧ M.mem n m ∧ Co_code_avoid_d Y T F m := by
  have ow := hw.isOrdinal K
  obtainₛ (point) f,ff,graph := ⟪j ∈ F ↦ b ∈ w |
    GhLarsonADIntersectionBound(w,T,z,j,b) ∧
      ∀ c ∈ b, ¬ GhLarsonADIntersectionBound(w,T,z,j,c)⟫ using J
  case value =>
    intro j jF
    obtain ⟨t,_,jt⟩ := fn.2.1 j (sub j jF)
    obtain ⟨b,bw,h⟩ := rows.2 i j z t iz jt (fun eq => ni (eq.symm ▸ jF))
    obtainₛ U,rr := ⟪b ∈ w | GhLarsonADIntersectionBound(w,T,z,j,b)⟫
    obtain ⟨d,dU,least⟩ := ow.wellOrder.least U (fun c cU => ((rr c).mp cU).1)
      ⟨b,(rr b).mpr ⟨bw,bw,t,jt,h⟩⟩
    obtain ⟨dw,read⟩ := (rr d).mp dU
    refine ⟨d,dw,⟨read,?_⟩,?_⟩
    · intro c cd hc
      rcases least c ((rr c).mpr ⟨hc.1,hc⟩) with eq|dc
      · have e := Z.1.eq_of_same_members d c eq
        subst c
        exact KP.mem_irrefl_d K d cd
      · exact KP.mem_irrefl_d K d ((ow.mem dw).transitive c cd d dc)
    · rintro c ⟨hc,lc⟩
      rcases ow.wellOrder.linear.compare d dw c hc.1 with eq|dc|cd
      · exact Z.1.eq_of_same_members d c eq
      · exact (lc d dc read).elim
      · rcases least c ((rr c).mpr ⟨hc.1,hc⟩) with eq|dc
        · have e := Z.1.eq_of_same_members d c eq
          subst c
          exact (KP.mem_irrefl_d K d cd).elim
        · exact (KP.mem_irrefl_d K d ((ow.mem dw).transitive c cd d dc)).elim
  obtainₛ S,ss := ⟪b ∈ w | ∃ j ∈ F, rd_entry0_sat_l(j,b,f)⟫
  have ff' : M.IsSetFunctionFromTo J f F S := by
    refine ⟨ff.1,ff.2.1,fun j jF => ?_⟩
    obtain ⟨b,bw,jb⟩ := ff.2.2 j jF
    exact ⟨b,(ss b).mpr ⟨bw,j,jF,jb⟩,jb⟩
  have sf := ZF.finite_image_l J Z hw fp ff' (fun b bS => ((ss b).mp bS).2)
  obtain ⟨a,aw,aa⟩ := ZF.finite_nat_bound_l J Z hw sf (fun b bS => ((ss b).mp bS).1)
  obtain ⟨b,bw,nb,ab⟩ : ∃ b, M.mem b w ∧ M.MemberSubset n b ∧ M.MemberSubset a b := by
    rcases ow.wellOrder.linear.compare n nw a aw with eq|na|an
    · exact ⟨a,aw,fun d dn => (eq d).mp dn,fun _ h => h⟩
    · exact ⟨a,aw,(ow.mem aw).transitive n na,fun _ h => h⟩
    · exact ⟨n,nw,fun _ h => h,(ow.mem nw).transitive a an⟩
  obtain ⟨subZ,inf⟩ := rows.1 i z iz
  obtain ⟨m,mz,bm⟩ := inf b bw
  have mw := subZ m mz
  have nm : M.mem n m := by
    rcases ow.wellOrder.linear.compare n nw b bw with eq|lt|gt
    · exact (Z.1.eq_of_same_members n b eq).symm ▸ bm
    · exact (ow.mem mw).transitive b bm n lt
    · exact (KP.mem_irrefl_d K b (nb b gt)).elim
  refine ⟨m,mw,mz,nm,?_⟩
  intro j jF t _ jt mt
  obtain ⟨c,cS,jc⟩ := ff'.2.2 j jF
  obtain ⟨_,t',jt',cb⟩ := ((graph j c).mp jc).2.1
  have et := (fn0_function_l K fn).1.2 j t t' jt jt'
  have cm := cb m mz (et ▸ mt)
  have mb := ab m ((ow.mem aw).transitive c (aa c cS) m cm)
  exact KP.mem_irrefl_d K b ((ow.mem bw).transitive m mb b bm)

#print axioms gh_larson_ad_gap

include Z in
/-- The two original coding tasks are genuinely dense for every row
and integer, with no ambient wellfoundedness assumption. -/
theorem gh_larson_ad_task_dense {w κ B V Y T P R i n : M.Domain}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y T)
    (rows : Co_ad_rows_d w T) (ik : M.mem i κ) (nw : M.mem n w) :
    ∃ D, Co_code_task0_d V B Y T P i n D ∧ Dense_set_d M P R P D := by
  obtainₛ D,dd := ⟪p ∈ P | Co_code_member0_d(V,B,Y,T,i,n,p)⟫
  have sub : M.MemberSubset D P := fun p pD => ((dd p).mp pD).1
  refine ⟨D,⟨sub,fun p pp => (dd p).trans (and_iff_right pp)⟩,⟨?_,?_⟩⟩
  · exact fun p pD => ⟨sub p pD,fun eq => KP.mem_irrefl_d K P (eq ▸ sub p pD)⟩
  · intro p pp _
    obtain ⟨s,F,tag,c⟩ := (O.point p).mp pp
    have put {t H : M.Domain}
        (cond : Co_code_cond_d K w κ B t H) (ext : Co_code_extend_d Y T s F t H)
        (hit : Co_code_hit0_d B Y T i n t H) :
        ∃ q, Below_d M P R P q p ∧ M.mem q D := by
      obtain ⟨q,qt⟩ := J.total t H
      have pq := (O.point q).mpr ⟨t,H,qt,cond⟩
      have tV := (pow t).mpr (fun m mt => wk m (cond.1 m mt))
      have HV := (pow H).mpr (fun j jH => (cond.2.2.1 j jH).1)
      exact ⟨q,⟨pq,fun eq => KP.mem_irrefl_d K P (eq ▸ pq),(O.edge pq pp qt tag).mpr ext⟩,
        (dd q).mpr ⟨pq,t,tV,H,HV,qt,hit⟩⟩
    by_cases iB : M.mem i B
    · obtain ⟨z,zY,iz⟩ := fn.2.1 i ik
      have ni : ¬ M.mem i F := fun iF => (c.2.2.1 i iF).2 iB
      obtain ⟨m,mw,mz,nm,avoid⟩ := gh_larson_ad_gap Z hw fn rows c.2.2.2
        (fun j jF => (c.2.2.1 j jF).1) iz ni nw
      obtainₛ t,tt := ⟪s ∪ {m}⟫
      refine put (t:=t) (H:=F) ⟨fun a at' => ((tt a).mp at').elim (c.1 a) (fun e => e.symm ▸ mw),
        ZF.finite_insert_l J Z hw c.2.1 tt,c.2.2⟩
        ⟨fun a as' => (tt a).mpr (.inl as'),fun _ h => h,?_⟩
        (.inr ⟨iB,z,zY,iz,m,(tt m).mpr (.inr rfl),nm,mz⟩)
      intro a at' ns
      exact (((tt a).mp at').resolve_left ns).symm ▸ avoid
    · obtainₛ H,hh := ⟪F ∪ {i}⟫
      exact put ⟨c.1,c.2.1,fun j jH => ((hh j).mp jH).elim (c.2.2.1 j)
        (fun e => e.symm ▸ ⟨ik,iB⟩),ZF.finite_insert_l J Z hw c.2.2.2 hh⟩
        ⟨fun _ h => h,fun j jF => (hh j).mpr (.inl jF),fun _ hs ns => (ns hs).elim⟩
        (.inl ⟨iB,(hh i).mpr (.inr rfl)⟩)

include Z in
theorem gh_larson_ad_generic_extension_code_of_rows
    {w κ B V Y T P R : M.Domain} {G : M.Domain → Prop}
    (O : Co_code_poset_d K w κ B Y T P R) (hw : M.IsOmega w)
    (wk : M.MemberSubset w κ) (pow : M.IsPowerSetOf V κ) (fn : Fn0_d κ Y T)
    (rows : Co_ad_rows_d w T) (g : Generic_d M P R P G) :
    ∃ e : M.Domain → (extension_l M Z P R P G).Domain,
      (∀ x, Gval_d M P R P G x (e x)) ∧ Function.Injective e ∧
      (∀ x y, (extension_l M Z P R P G).mem y (e x) ↔ ∃ a, M.mem a x ∧ e a = y) ∧
      ∃ a, Co_code_real_d (e w) (e B) (e T) a :=
  gh_larson_ad_generic_extension_code Z (V:=V) O hw fn g
    (fun _ ik _ nw => gh_larson_ad_task_dense Z O hw wk pow fn rows ik nw)

#print axioms gh_larson_ad_task_dense
#print axioms gh_larson_ad_generic_extension_code_of_rows

end UltimateL.Intro.RankMarker
