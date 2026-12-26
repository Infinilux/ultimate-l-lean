import UltimateL_WoodinGHWoodinProductLabels
import UltimateL_WoodinGHWoodinProductFilterDecode
import UltimateL_WoodinGHWoodinProductNativePoint

/-! # The actual product filter decodes the exterior real, and conversely

The ground label table works on every exterior point. Fineness selects the
indices containing the real. The ordinary finite-word cylinder table recovers
the real by taking the union of its selected prefixes. -/
namespace UltimateL.Intro.RankMarker.WoodinProduct.Hod
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal FilterZF
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
variable {I U F P w S x T G : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w) (params : Fn0_d I P F) (u : Maximal_d (ℳ:=M) I U) (cc : Cc_d w I U)
local_alias "H" => model Z u.1 F
local_alias "e" => fullMap Z hw dc params u cc
local_alias "W" => ZFC.models_zf_l (model_zfc Z params u)
set_option maxHeartbeats 1200000

theorem native_recovery (space : Fseq_space_d J w w S) (B L C : Section I F)
    (labs : ∀ i : Index I, GhWideTraceLabels Z w S (param params i) i.val (val B i))
    (reps : ∀ i : Index I, GhWideTraceReps Z (param params i) (val B i) (val L i))
    (fns : ∀ i : Index I, Fn0_d S (val B i) (val C i))
    (cyl : ∀ i : Index I, GhWideCylinderTable Z w S i.val (val B i) (val L i) (val C i))
    (a b : Section I F) (ar : ∀ i : Index I, val a i=w) (br : ∀ i : Index I, val b i=S)
    (fx : Fn0_d w w x) (fine : Large I U fun i => M.mem x i.val)
    (trueRow : ∀ (i : Index I) q, Rd_entry_d i.val q T ↔
      M.mem x i.val ∧ M.mem q (val B i) ∧ GhWideAt Z w S (val L i) q x)
    (small : M.MemberSubset G (e.map (germ u.1 B)))
    (pointSet : ∀ q : H.Domain, M.mem (e.map q) G ↔ point u.1 T q) :
    RecoveryData Z w S (e.map (germ u.1 B)) (e.map (germ u.1 L)) (e.map (germ u.1 C)) x G := by
  have pull := @image_entry_pull_l H M (ZF.modelsKP W) Z.1 e.map e.inj e.full
  have represent (q : H.Domain) : ∃ r : Section I F, germ u.1 r=q := Quotient.exists_rep q
  have pick (q : Section I F) (qb : H.mem (germ u.1 q) (germ u.1 B)) :
      M.mem (e.map (germ u.1 q)) G ↔ Large I U (fun i => GhWideAt Z w S (val L i) (val q i) x) := by
    refine (pointSet _).trans ((point_read u.1 T q).trans ?_)
    exact ⟨fun h => large_mono h (fun i k => ((trueRow i _).mp k).2.2),
      fun h => large_mono (large_and u.1 fine (large_and u.1 ((read_mem Z u.1 q B).mp qb) h))
        (fun i v => (trueRow i _).mpr v)⟩
  have tab (q d : Section I F) (rd : Rd_entry_d (e.map (germ u.1 q)) (e.map (germ u.1 d)) (e.map (germ u.1 L))) :=
    external_table_entry Z hw dc params u cc B L labs reps space a b q d ar br rd
  have eqS := (rigid_words Z hw dc params u cc space a b ar br).2
  refine ⟨?_,?_,?_,?_⟩
  · intro q d rd
    obtain ⟨s,c,_,rfl,rfl⟩ := pull rd
    obtain ⟨s',rfl⟩ := represent s
    obtain ⟨c',rfl⟩ := represent c
    exact (tab s' c' rd).2.1
  · intro q
    constructor
    · intro qg
      have qb := small q qg
      obtain ⟨s,sb,rfl⟩ := (e.full _ q).mp qb
      obtain ⟨s',rfl⟩ := represent s
      obtain ⟨c,rd,_,yes⟩ := external_label_read Z hw dc params u cc B L labs reps space a b s' ar br sb
      exact ⟨qb,_,rd,(yes x fx).mpr ((pick s' sb).mp qg)⟩
    · rintro ⟨_,d,rd,hit⟩
      obtain ⟨s,c,_,rfl,rfl⟩ := pull rd
      obtain ⟨s',rfl⟩ := represent s
      obtain ⟨c',rfl⟩ := represent c
      have h := tab s' c' rd
      exact (pick s' h.1).mpr ((h.2.2 x fx).mp hit)
  · have fn := (native_functions Z hw dc params u cc b B C).mpr
      ⟨I,u.1.2.1,fun i _ => by
        change Fn0_d (val b i) (val B i) (val C i)
        rw [br i]; exact fns i⟩
    exact eqS ▸ fn
  · intro s q sq
    obtain ⟨s₀,q₀,_,rfl,rfl⟩ := pull sq
    obtain ⟨s',rfl⟩ := represent s₀
    obtain ⟨q',rfl⟩ := represent q₀
    have edges := (native_entry Z hw dc params u cc s' q' C).mp sq
    have ss : M.mem (e.map (germ u.1 s')) S := by
      apply eqS ▸ e.mem.mpr ((read_mem Z u.1 s' b).mpr ?_)
      exact large_mono edges (fun i r => (br i).symm ▸ ((cyl i).2 _ _).mp r |>.1)
    have qb : H.mem (germ u.1 q') (germ u.1 B) :=
      (read_mem Z u.1 q' B).mpr (large_mono edges (fun i r => (((cyl i).2 _ _).mp r).2.1))
    let word := e.map (germ u.1 s')
    obtain ⟨n,nw,fn⟩ := (space word).mp ss
    have localWord i p (_ : Rd_entry_d i p F) : Hb_d p word := by
      obtain ⟨d,eq⟩ := row_space Z hw space p
      exact ha_trans_l d.property (eq.symm ▸ ss)
    obtain ⟨sw,swc⟩ := constant_section Z word localWord
    have scv := (constant_value_iff Z hw dc params u cc).mpr (show ∃ t : Section I F,
      (∀ i : Index I, val t i=word) ∧ e.map (germ u.1 t)=e.map (germ u.1 sw) from ⟨sw,swc,rfl⟩)
    have ident := constant_word Z hw dc params u cc nw (fn0_of_function_l K fn) scv
    have equiv : germ u.1 s'=germ u.1 sw := e.inj ident
    have roweq : Large I U (fun i => val s' i=word) :=
      large_mono (show Large I U (fun i => val s' i=val sw i) from Quotient.exact equiv) (fun i h => h.trans (swc i))
    refine (pick q' qb).trans ?_
    have know := large_and u.1 (large_and u.1 fine edges) roweq
    constructor
    · intro yes
      exact (large_constant u _).mp (large_mono (large_and u.1 know yes) (fun i h => by
        have isPrefix := ((((cyl i).2 _ _).mp h.1.1.2).2.2 x h.1.1.1).mp h.2
        change M.MemberSubset word x
        exact h.1.2 ▸ isPrefix))
    · intro yes
      exact large_mono know (fun i h => ((((cyl i).2 _ _).mp h.1.2).2.2 x h.1.1).mpr (h.2.symm ▸ yes))

#print axioms native_recovery
end UltimateL.Intro.RankMarker.WoodinProduct.Hod
