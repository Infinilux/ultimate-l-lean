import UltimateL_WoodinGHMovingInitial

/-! A single same-answer map carries every old row and every individual
write. It need not fix the code, the height, the input assignment or
the value written by a quantifier. -/

namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel Internal Descriptive LargeCardinal FilterZF Ideal Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

open UltimateL.Sealing.Reduction UltimateL.Intro.Wadge UltimateL.Intro.WeakCollapse
open UltimateL.Intro.Remark44.Bounded InnerModel.Relative Pmax
variable {w R A B C T H X Y D E L P Q S G F a b c d f g h i j k m n p q r s t u v x y z : M.Domain}
variable (hw : M.IsOmega w) (dc : Dc_d J w)
variable (φ : Formula 1 2) (cl : φ.FreeClosed)

variable {α β U V W e o l B' C' D' E' F' G' H' R' S' V' b' c' d' g' k' s' u' v' x' y' z' : M.Domain}

structure GhMovingTransport (w f m F V S E W S' E' : M.Domain) : Prop where
  total : ∀ u, M.mem u E → ∃ u', Rd_entry_d u u' f
  single : ∀ {u u' v'}, Rd_entry_d u u' f → Rd_entry_d u v' f → u' = v'
  rows : GhHoldTransfer Z f m F V S E W S' E'
  write : ∀ {u u' i v b b'}, Rd_entry_d u u' f → M.mem i w → M.mem v V →
    Senv_update_d J u i v b → Rd_entry_d b b' f →
    ∃ v', Rd_entry_d v v' f ∧ M.mem v' W ∧ Senv_update_d J u' i v' b'

variable (map : GhHullMap Z w T B C f) (rc : Rd_closed_d C)
  (tt : M.TransitiveSet T) (rt : Rd_closed_d T)

include hw map rc tt rt in
theorem gh_moving_transport (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (src : GhHoldTable Z C w V E m F c S H)
    (dst : GhHoldTable Z T w W E' m F c' S' H') (vw : Rd_entry_d V W f) :
    GhMovingTransport Z w f m F V S E W S' E' := by
  have rows := gh_hold_transfer Z hw map rc tt rt tb rb wb src dst vw
  obtain ⟨_,vc,sp,_⟩ := gh_hold_contents Z src
  obtain ⟨d,R,d',R',p,p',emb⟩ := map.2.2.2.2
  have fn := emb.1.1
  refine ⟨?_,fun {u u' v'} => fn.1.2 u u' v',rows,?_⟩
  · intro u ue
    obtain ⟨u',_,uu⟩ := fn.2.2 u (map.1 E sp.1 u ue)
    exact ⟨u',uu⟩
  intro u u' i v b b' uu iw vv upd bb
  obtain ⟨v',_,fv⟩ := fn.2.2 v (map.1 V vc v vv)
  have ii := map.2.2.2.1 i (tb w wb i iw)
  exact ⟨v',fv,(emb.member_l J Z hw p p' fv vw).mp vv,
    (gh_hold_update Z hw map rc tt rt uu ii fv bb).mp upd⟩

include Z in
theorem gh_moving_init_unique (a : GhMovingInit_d J w V s x g)
    (b : GhMovingInit_d J w V s x h) : g = h := by
  obtain ⟨e,n,u,zero,_,par,fill,put⟩ := a
  obtain ⟨e',n',u',zero',_,par',fill',put'⟩ := b
  obtain rfl := Z.1.eq_of_same_members e e' fun i => iff_of_false (zero i) (zero' i)
  obtain rfl := Z.1.eq_of_same_members n n' fun i => (par.2.1 i).trans (par'.2.1 i).symm
  obtain rfl := senv_fill_unique_l J Z.1 fill fill'
  exact senv_update_unique_l J Z.1 put put'

include hw in
theorem gh_moving_key_init (tc : M.TransitiveSet C) (rd : Rd_closed_d C)
    (fr : GhCutFrame Z C w q y α V E) (key : GhMovingKey Z C w q α V a s)
    (sc : M.mem s C) (tape : GhExitTape Z w q x α V m F k g) :
    GhMovingInit_d J w V s x g := by
  obtain ⟨wc,_,vc,_⟩ := gh_hold_domain Z fr
  have ac : M.mem a C := by
    obtain ⟨_,_,_,_,_,_,⟨_,_,_,_,_,_,_,_,pr,_⟩,_⟩ := key
    exact (gh_cut_program Z hw rd tc wc pr).1
  exact (gh_moving_match Z hw tc rd wc vc ac sc key fr tape).2.2.2

include hw map rc tt rt in
set_option maxHeartbeats 3900000 in
theorem gh_moving_image (tb : M.TransitiveSet B) (rb : Rd_closed_d B) (wb : M.mem w B)
    (qr : Rd_entry_d q r f) (xx : Rd_entry_d x x f)
    (first : GhCutFrame Z C w q y α V E) (second : GhCutFrame Z T w r y β W E')
    (src : GhMovingInput Z C w q x α V E m F k g S) :
    ∃ g' S', Rd_entry_d α β f ∧ Rd_entry_d V W f ∧ Rd_entry_d g g' f ∧
      GhMovingInput Z T w r x β W E' m F k g' S' ∧ GhMovingTransport Z w f m F V S E W S' E' := by
  obtain ⟨left,km,ge,c,H,tab⟩ := src
  obtain ⟨wc,vc,sp,_⟩ := gh_hold_contents Z tab
  have xv : M.mem x V := by
    obtain ⟨_,_,_,e,_,_,_,_,_,_,_,_,_,_,_,_,put,_⟩ := left
    have entry : Rd_entry_d e x g := (put.2 e x).mpr (.inl ⟨rfl,rfl⟩)
    exact (gh_move_stable Z map.1 rc wc vc sp g ge).1.output_mem_of_pairMember entry
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,vw,_⟩ :=
    gh_moving_rows Z hw map rc tt rt tb rb wb qr first second left
  have xw : M.mem x W := by
    obtain ⟨_,_,_,_,mc,mt,emb⟩ := map.2.2.2.2
    exact (emb.member_l J Z hw mc mt xx vw).mp xv
  obtain ⟨m',F',k',g',c',S',H',right,tab',_,gp,_⟩ := gh_moving_input Z hw tt rt second xw
  obtain ⟨ab,_,rfl,rfl,rfl,a,s,s',ss,key,out⟩ :=
    gh_moving_levels Z hw map rc tt rt tb rb wb qr first second left right
  have move := gh_moving_transport Z hw map rc tt rt tb rb wb tab tab' vw
  obtain ⟨u,gu⟩ := move.total g ge
  have fn := (gh_echo_elem_inj Z (show GhEchoElem Z w C T f from map.2.2.2.2)).1
  have before := gh_moving_key_init Z hw map.1 rc first key (fn.input_mem_of_pairMember ss) left
  have after := gh_moving_key_init Z hw tt rt second out (fn.output_mem_of_pairMember ss) right
  have mapped := (gh_moving_init_image Z hw map rc tt rt (map.2.2.2.1 w wb) vw ss xx gu).mp before
  obtain rfl := gh_moving_init_unique Z mapped after
  exact ⟨u,S',ab,vw,gu,⟨right,km,gp,c',H',tab'⟩,move⟩

#print axioms gh_moving_transport
#print axioms gh_moving_init_unique
#print axioms gh_moving_key_init
#print axioms gh_moving_image
end UltimateL.Intro.RankMarker
