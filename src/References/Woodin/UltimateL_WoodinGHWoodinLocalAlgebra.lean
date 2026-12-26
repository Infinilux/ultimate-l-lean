import UltimateL_WoodinGHWoodinWideTraceOrder
import UltimateL_WoodinGHWoodinWideOperations
import UltimateL_WoodinGHWoodinTraceForcing

/-! Woodin, Theorem 1.63, local step before the ultraproduct.
An ordinal-labelled complete Boolean algebra of the actual relative HOD,
quotienting genuine codes by their ambient trace on the original sample.
Every real of that sample defines a generic ultrafilter on this very algebra.
The sample itself need only be OD(p), not hereditarily OD(p). -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal BooleanZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 4000000

theorem gh_woodin_local_hod_code_algebra {w S p σ : M.Domain} (hw : M.IsOmega w)
    (hs : Hb_d p S) (os : Ob_d p σ) :
    let N := hb_model_l Z p
    let W := hb_model_zf_l Z p
    let I := kp_pair_l (ZF.modelsKP W)
    ∃ B O z L : N.Domain, GhWideTraceLabels Z w S p σ B.val ∧
      GhWideTraceReps Z p B.val L.val ∧ GhWideOrderLaw Z w S σ B.val L.val O.val ∧
      Cba_d I B O z ∧
      ∀ x, M.mem x σ → Generic_d N B O z (fun q => N.mem q B ∧ GhWideAt Z w S L.val q.val x) := by
  let N := hb_model_l Z p
  let W := hb_model_zf_l Z p
  let I := kp_pair_l (ZF.modelsKP W)
  let e : FullMap N M := ⟨Subtype.val,fun _ _ h => Subtype.ext h,
    fun a y => ⟨fun h => ⟨(⟨y,ha_trans_l a.property h⟩ : N.Domain),h,rfl⟩,fun ⟨_,h,eq⟩ => eq ▸ h⟩⟩
  let si : N.Domain := ⟨S,hs⟩
  obtain ⟨v,vw⟩ := ZF.exists_omega W
  have vw' := image_omega_kp_l e.map e.inj e.full W K vw
  have veq : e.map v = w := vw'.eq_l Z.1 hw
  subst w
  have ow := ob_ordinal_l Z p (vw'.isOrdinal K)
  have oS := oa_bracket_l.mp (ha_oa_l hs)
  obtain ⟨B,hb,labels⟩ := gh_wide_trace_labels Z ow oS os
  obtain ⟨C,L,hl,fn,reps⟩ := gh_wide_trace_representatives Z hb labels
  obtain ⟨O,ho,ord⟩ := gh_wide_local_order Z ow oS os hb hl
  let bi : N.Domain := ⟨B,hb⟩
  let li : N.Domain := ⟨L,hl⟩
  let oi : N.Domain := ⟨O,ho⟩
  let X := { x : M.Domain // M.mem x σ }
  let view (q : N.Domain) (x : X) : Prop := GhWideAt Z (e.map v) S L (e.map q) x.val
  have onto α (ord : M.IsOrdinal α) : ∃ b, e.map b = α := ⟨⟨α,ha_ordinal_l Z false p ord⟩,rfl⟩
  have abs (c : N.Domain) := gh_wide_code_absolute Z W e (S:=si) (c:=c) vw vw' onto
  have ent := image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  have pull := @image_entry_pull_l N M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  have classOf (c : N.Domain) (code : GhWideCode W v si c) :
      ∃ q, N.mem q bi ∧ ∀ x : X,
        view q x ↔ GhWideCodeRead Z (e.map v) S (e.map c) x.val := by
    obtain ⟨q,qb,read⟩ := gh_wide_class_of_valid_code Z labels reps c.property ((abs c).mp code)
    exact ⟨⟨q,ha_trans_l hb qb⟩,qb,fun x => read x.val x.property⟩
  have tableFn : N.IsSetFunction I li := by
    refine ⟨?_,?_⟩
    · intro r hr
      obtain ⟨a,b,kp⟩ := fn.1.1 (e.map r) hr
      obtain ⟨a',b',k,_,_⟩ := image_kpair_pull_l (ZF.modelsKP W) Z.1 e.map e.inj e.full kp
      exact ⟨a',b',k⟩
    · intro q c d qc qd
      exact e.inj (fn.1.2 (e.map q) (e.map c) (e.map d) ((ent q c li).mp qc) ((ent q d li).mp qd))
  have tableLaw {i d : N.Domain} (id : Rd_entry_d i d li) :
      N.IsOrdinal i ∧ GhWideCode W v si d := by
    obtain ⟨ib,desc⟩ := (reps.2 _ _).mp ((ent i d li).mp id)
    obtain ⟨Y,y⟩ := (labels _).mp ib
    obtain ⟨c,qc,_,cd,_⟩ := y.1
    obtain rfl := ob_eval_unique_l J Z qc desc
    have o : M.IsOrdinal (e.map i) := desc.elim fun _ h => od_eval_ordinal_l J Z h.1
    exact ⟨(KP.kp_ord_image_l (ZF.modelsKP W) K e.map e.inj e.full).mpr o,(abs d).mpr cd⟩
  have field : GhTraceSetField W bi oi view := by
    constructor
    · intro a b ab bb
      refine (ent a b oi).trans ((ord.2 _ _).trans ⟨?_,?_⟩)
      · exact fun h x => h.2.2 x.val x.property
      · exact fun h => ⟨ab,bb,fun x xs => h ⟨x,xs⟩⟩
    · intro a b ab bb eq
      exact e.inj (gh_wide_label_ext Z labels reps ab bb (fun x xs => eq ⟨x,xs⟩))
    · intro q qb
      obtain ⟨_,c,_,_,hc,code,_,reads⟩ := gh_wide_label_read Z labels reps (q:=e.map q) qb
      let d : N.Domain := ⟨c,hc⟩
      obtain ⟨n,_,nv,nr⟩ := gh_wide_inner_neg_all_reals Z W e vw vw' ((abs d).mpr code)
      obtain ⟨a,ab,ar⟩ := classOf n nv
      exact ⟨a,ab,fun x => (ar x).trans ((nr x.val).trans (not_congr (reads x.val).symm))⟩
    · intro D _sub
      obtain ⟨c,ok,read⟩ := gh_wide_inner_union_on Z W e vw vw' tableFn
        (D:=D) (S:=si) (fun _ _ id _ => tableLaw id)
      obtain ⟨a,ab,ar⟩ := classOf c ok
      refine ⟨a,ab,fun x => (ar x).trans ((read x.val).trans ⟨?_,?_⟩)⟩
      · rintro ⟨i,d,id,di,yes⟩
        exact ⟨i,id,e.map d,(ent i d li).mp di,yes⟩
      · rintro ⟨i,id,d,di,yes⟩
        obtain ⟨j,b,jb,eq,be⟩ := pull (F:=li) di
        exact ⟨i,b,id,e.inj eq ▸ jb,be.symm ▸ yes⟩
  obtain ⟨z,ba,_,all⟩ := gh_woodin_cba_generic_of_trace_field W view field
  exact ⟨bi,oi,z,li,labels,reps,ord,ba,fun x xs => all ⟨x,xs⟩⟩

#print axioms gh_woodin_local_hod_code_algebra
end UltimateL.Intro.RankMarker
