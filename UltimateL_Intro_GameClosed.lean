import UltimateL_Intro_GamePlay

/-!
# Finite agreement of simulated plays

Agreement of x, y and z up to and including n implies agreement of
the simulated alternating play through n. Thus obedience to a strategy
is a closed condition on triples; no external topological compactness
or countability of a model is required.
-/

namespace UltimateL.Intro.Wadge
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}}


variable {Z : M.Models ZF} {w R T L H J σ r r' x x' y y' z z' u i n : M.Domain}
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

def MatchAt (i x x' : M.Domain) : Prop :=
  ∀ a, Rd_entry_d (M := M) i a x → Rd_entry_d (M := M) i a x'

theorem match_prefix {s : M.Domain} (fs : M.IsSetFunctionFromTo I s u w)
    (fx : M.IsSetFunctionFromTo I x w w) (sx : M.MemberSubset s x)
    (sx' : M.MemberSubset s x') (hi : M.mem i u) : MatchAt (M := M) i x x' := by
  intro a ea
  obtain ⟨v,_,p,hp,ep⟩ := fs.2.2 i hi
  obtain rfl := fx.1.2 i a v ea ⟨p,hp,sx p ep⟩
  exact ⟨p,hp,sx' p ep⟩

variable (g : Game Z w R T L H J)
include g

theorem Game.replay
    (p : Play I L H J R r x y z) (p' : Play I L H J R r' x' y' z')
    (agree : ∀ i, M.mem i u → MatchAt (M := M) i x x' ∧ MatchAt (M := M) i y y' ∧
       MatchAt (M := M) i z z')
    (ord : M.IsOrdinal u) (hn : M.mem n w) (nu : M.mem n u) :
    MatchAt (M := M) n r r' := by
  intro a ea
  obtain ⟨ex,t,_,et,yt⟩ := p
  obtain ⟨ex',t',_,et',yt'⟩ := p'
  obtain ⟨i,hi,e|e⟩ := g.turns.cover n hn
  · have iu : M.mem i u := (g.turns.lowL i n e).elim (fun eq => eq.symm ▸ nu)
      (ord.transitive n nu i)
    have ia := (agree i iu).1 a ((ex.2 i a).mpr ⟨n,e,ea⟩)
    obtain ⟨m,em,ma⟩ := (ex'.2 i a).mp ia
    exact (g.turns.left.1.1.2 i m n em e) ▸ ma
  · have iu := ord.transitive n nu i (g.turns.lowH i n e)
    have ia := (et.2 i a).mpr ⟨n,e,ea⟩
    obtain ⟨b,c,ib,ic,bc⟩ := (yt.2 i a).mp ia
    have ia' := (yt'.2 i a).mpr ⟨b,c,(agree i iu).2.1 b ib,(agree i iu).2.2 c ic,bc⟩
    obtain ⟨m,em,ma⟩ := (et'.2 i a).mp ia'
    exact (g.turns.right.1.1.2 i m n em e) ▸ ma


omit g in
theorem transfer_cut (Z : M.Models ZF) {s : M.Domain} (hw : M.IsOmega w) (hn : M.mem n w)
    (fr : M.IsSetFunctionFromTo I r w w) (fr' : M.IsSetFunctionFromTo I r' w w)
    (cut : M.IsRestrictionOf I s r n) (agree : ∀ i, M.mem i n → MatchAt (M := M) i r r') :
    M.IsRestrictionOf I s r' n := by
  obtain ⟨t,ft,ht,uniq⟩ := ds_prefix_l I Z hw fr hn
  obtain rfl := uniq s cut
  apply (ds_restrict_iff_l I ft fr'.1).mpr
  intro p hp
  obtain ⟨i,a,ia⟩ := ft.1.1 p hp
  obtain ⟨hi,ea⟩ := (ht.2 i a).mp ⟨p,ia,hp⟩
  obtain ⟨q,ia',hq⟩ := agree i hi a ea
  exact I.unique ia' ia ▸ hq

def Graph (Z : M.Models ZF) (b : Bool) (w R L H J σ G : M.Domain) : Prop :=
  ∀ x, M.mem x R → ∀ y, M.mem y R → ∀ z, M.mem z R →
    (Triple (M := M) G x y z ↔
      ∃ r, M.mem r R ∧ Play (kp_pair_l (ZF.modelsKP Z)) L H J R r x y z ∧
        Gm_follows_d (kp_pair_l (ZF.modelsKP Z)) b w σ r)

set_option maxHeartbeats 600000 in
theorem Game.closed {G : M.Domain} {b : Bool} (graph : Graph Z b w R L H J σ G) :
    Closed (M := M) R T G := by
  intro x hx y hy z hz miss
  apply Classical.byContradiction
  intro noBox
  obtain ⟨r,hr,p⟩ := g.realize hx hy hz
  apply miss
  refine (graph x hx y hy z hz).mpr ⟨r,hr,p,?_⟩
  intro n hn turn a cut d nd
  obtain ⟨u,su,hu⟩ := g.reals.1.1.2 n hn
  have fx := (g.reals.2 x).mp hx
  have fy := (g.reals.2 y).mp hy
  have fz := (g.reals.2 z).mp hz
  obtain ⟨s,fs,cs,_⟩ := ds_prefix_l I Z g.reals.1 fx hu
  obtain ⟨t,ft,ct,_⟩ := ds_prefix_l I Z g.reals.1 fy hu
  obtain ⟨v,fv,cv,_⟩ := ds_prefix_l I Z g.reals.1 fz hu
  have sx := (ds_restrict_iff_l I fs fx.1).mp cs
  have ty := (ds_restrict_iff_l I ft fy.1).mp ct
  have vz := (ds_restrict_iff_l I fv fz.1).mp cv
  apply Classical.byContradiction
  intro fail
  refine noBox ⟨s,(g.finite s).mpr ⟨u,hu,fs⟩,t,(g.finite t).mpr ⟨u,hu,ft⟩,
    v,(g.finite v).mpr ⟨u,hu,fv⟩,sx,ty,vz,?_⟩
  intro x' hx' y' hy' z' hz' sx' ty' vz' triple
  obtain ⟨r',hr',p',follow⟩ := (graph x' hx' y' hy' z' hz').mp triple
  have agree (i : M.Domain) (hi : M.mem i w) (iu : M.mem i u) :
      MatchAt (M := M) i r r' :=
    g.replay p p' (fun _ h =>
      ⟨match_prefix (Z := Z) fs fx sx sx' h,match_prefix (Z := Z) ft fy ty ty' h,
       match_prefix (Z := Z) fv fz vz vz' h⟩)
      (g.reals.1.members_areOrdinals (ZF.modelsKP Z) u hu) hi iu
  have cut' := transfer_cut Z g.reals.1 hn ((g.reals.2 r).mp hr) ((g.reals.2 r').mp hr') cut
    (fun i hi => agree i ((g.reals.1.isOrdinal (ZF.modelsKP Z)).transitive n hn i hi)
      ((su i).mpr (.inl hi)))
  exact fail (follow n hn turn a cut' d (agree n hn su.predecessor_mem d nd))

end UltimateL.Intro.Wadge
