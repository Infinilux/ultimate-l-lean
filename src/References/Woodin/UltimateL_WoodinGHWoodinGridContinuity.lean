import UltimateL_WoodinGHWoodinTupleGrid
import UltimateL_WoodinGHWoodinRelativePull
import YesMetaZFC.SetTheory.InnerModel.OD.Relations

/-! Uniform continuity of the genuine map y ↦ Pack(first n rows of y).
At a model-natural depth d the necessary input depth is bounded by a
single model-natural diagonal pairing code, including when n and d
are externally nonstandard. Thus any old wide code pulls back to an
actual old code with the right semantics on every ambient driving real. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Descriptive Internal
open UltimateL.Sealing
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K
set_option maxHeartbeats 2200000

private theorem square_lt {w a b h k D : M.Domain} (hw : M.IsOmega w) (hh : M.mem h w)
    (ah : M.mem a h) (bh : M.mem b h) (pk : Oc_pair_d J a b k) (dd : Oc_pair_d J h h D) : M.mem k D := by
  have ow := hw.isOrdinal K
  have aw := ow.transitive h hh a ah
  have bw := ow.transitive h hh b bh
  obtain ⟨_,p,kp,pc⟩ := pk
  obtain ⟨_,q,kq,qd⟩ := dd
  obtainₛ X,grid := ⟪w × w⟫ using J
  obtain ⟨R,rel,wo⟩ := ZF.exists_canonicalOrdinalPairWellOrder Z J ow grid
  obtain ⟨_,⟨F,fc,_⟩,_⟩ := ZF.wellOrderType_existsUnique Z J wo
  have px := (grid p).mpr ⟨a,aw,b,bw,kp⟩
  have qx := (grid q).mpr ⟨h,hh,h,hh,kq⟩
  obtain ⟨m,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow aw bw
  have mh : M.mem m h := mx.elim (fun v => v.1.symm ▸ ah) (fun v => v.1.symm ▸ bh)
  exact (fc.relation_iff_mem Z J wo (oc_at_function_l J Z ow rel fc px pc)
    (oc_at_function_l J Z ow rel fc qx qd)).mp ((rel.2.2 p q).mpr
      ⟨px,qx,a,b,h,h,m,h,kp,kq,mx,.inl ⟨rfl,.inl rfl⟩,.inl mh⟩)

theorem gh_woodin_grid_modulus {w R n d : M.Domain} (real : Baire_d J w R) (nw : M.mem n w) (dw : M.mem d w) :
    ∃ D, M.mem D w ∧ ∀ y y' x x', GhWoodinGridPack Z w R n y x → GhWoodinGridPack Z w R n y' x' →
      (∀ j,M.mem j D → ∀ a,Rd_entry_d j a y ↔ Rd_entry_d j a y') →
      ∀ k,M.mem k d → ∀ v,Rd_entry_d k v x ↔ Rd_entry_d k v x' := by
  have ow := real.1.isOrdinal K
  obtain ⟨m,mx⟩ := Structure.IsOrdinalMaximum.exists_of_mem Z.1 ow nw dw
  have mw := mx.mem nw dw
  obtain ⟨D,di⟩ := oc_pair_exists_l J Z (ow.mem mw) (ow.mem mw)
  refine ⟨D,oc_pair_natural_l J Z real.1 mw mw di,?_⟩
  rintro y y' x x' ⟨t,gt,px⟩ ⟨u,gu,px'⟩ near
  apply rs_pack_prefix_l Z real dw (fn0_function_l K gt.1) (fn0_function_l K gu.1) px px'
  intro i a b ia ib j jd v
  obtain ⟨inn,row⟩ := (gt.2 i a).mp ia
  obtain ⟨_,row'⟩ := (gu.2 i b).mp ib
  have im : M.mem i m := mx.left_mem_or_eq.elim (fun nm => (ow.mem mw).transitive n nm i inn) (· ▸ inn)
  have jm : M.mem j m := mx.right_mem_or_eq.elim (fun dm => (ow.mem mw).transitive d dm j jd) (· ▸ jd)
  refine (row.2 j v).trans ((and_congr_right fun _ => exists_congr fun k => and_congr_right fun code =>
    near k (square_lt Z real.1 mw im jm code di) v).trans (row'.2 j v).symm)

theorem gh_woodin_grid_pull {w R S p n c : M.Domain} (real : Baire_d J w R)
    (words : Fseq_space_d J w w S) (nw : M.mem n w) (hc : Hb_d p c) (code : GhWideCode Z w S c) :
    ∃ d,Hb_d p d ∧ GhWideCode Z w S d ∧ ∀ y x,M.mem y R → GhWoodinGridPack Z w R n y x →
      (GhWideCodeRead Z w S d y ↔ GhWideCodeRead Z w S c x) := by
  let φ : BinarySchema 3 := ⟨closedₛ ghWoodinGridPack_m (.bound 2) (.bound 3) (.bound 4) (.bound 1) .newest⟩
  let ρ : Env M 3 := ⟨fun i => [w,R,n].get i,fun _ => p⟩
  have ow := real.1.isOrdinal K
  have pars : ∀ i,Ob_d p (ρ.bound i) :=
    Fin.cases (ob_ordinal_l Z p ow) (Fin.cases (gh_woodin_baire_od Z real p) (Fin.cases (ob_ordinal_l Z p (ow.mem nw)) (fun i => i.elim0)))
  obtain ⟨T,ot,_,rc⟩ := ob_relation_l Z p φ ρ pars (gh_woodin_baire_od Z real p)
  have law y x : Rd_entry_d y x T ↔ M.mem y R ∧ M.mem x R ∧ GhWoodinGridPack Z w R n y x := by
    refine (rc y x).trans (and_congr_right fun _ => and_congr_right fun _ => ?_)
    simp only [φ,schema_eval,ghWoodinGridPack_sat_l Z]
    rfl
  have fn {t x : M.Domain} (p : GhWoodinGridPack Z w R n t x) : Fn0_d w w x := p.choose_spec.2.1.1
  obtain ⟨d,hd,vd,rd⟩ := gh_woodin_relative_continuous_pull Z real.1 words ot hc code (fun y x xy s ss sx => by
    obtain ⟨yr,_,gx⟩ := (law y x).mp xy
    obtain ⟨l,lw,sf⟩ := (words s).mp ss
    obtain ⟨D,Dw,mu⟩ := gh_woodin_grid_modulus Z real nw lw
    obtain ⟨t,tf,cut,_⟩ := ds_prefix_l J Z real.1 ((real.2 y).mp yr) Dw
    have ty := (ds_restrict_iff_l J tf ((real.2 y).mp yr).1).mp cut
    refine ⟨t,(words t).mpr ⟨D,Dw,tf⟩,ty,?_⟩
    intro u v uv tu z zs
    obtain ⟨ur,_,gv⟩ := (law u v).mp uv
    have uf := (real.2 u).mp ur
    have same j (jd : M.mem j D) a : Rd_entry_d j a y ↔ Rd_entry_d j a u := by
      obtain ⟨b,_,jb⟩ := tf.2.2 j jd
      obtain ⟨q,kp,qt⟩ := jb
      have by' : Rd_entry_d j b y := ⟨q,kp,ty q qt⟩
      have bu : Rd_entry_d j b u := ⟨q,kp,tu q qt⟩
      exact ⟨fun ja => ((real.2 y).mp yr).1.2 j b a by' ja ▸ bu,fun ja => uf.1.2 j b a bu ja ▸ by'⟩
    obtain ⟨j,a,kp⟩ := sf.1.1 z zs
    have jl := sf.input_mem_of_pairMember (show Rd_entry_d j a s from ⟨z,kp,zs⟩)
    obtain ⟨q,kq,qv⟩ := (mu y u x v gx gv same j jl a).mp ⟨z,kp,sx z zs⟩
    exact J.unique kq kp ▸ qv)
  exact ⟨d,hd,vd,fun y x yr gx => rd y x ((law y x).mpr ⟨yr,(real.2 x).mpr (fn0_function_l K (fn gx)),gx⟩)⟩

#print axioms gh_woodin_grid_modulus
#print axioms gh_woodin_grid_pull
end UltimateL.Intro.RankMarker
