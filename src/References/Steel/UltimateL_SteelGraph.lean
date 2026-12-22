import UltimateL_SteelContinuous
import UltimateL_Intro_ClosedTriples
import YesMetaZFC.SetTheory.InnerModel.Recursion.Composition

namespace UltimateL.Sealing.Reduction
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel Internal Descriptive
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Intro UltimateL.Intro.Wadge
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)

set_option maxHeartbeats 600000 in
/-- Use the existing real coding of closed triples, ignoring the
third coordinate. A failed graph entry has a finite witness. -/
theorem closed_graph {w R T h : M.Domain} (real : Baire_d I w R)
    (finite : Fseq_space_d I w w T) (map : Map (M := M) w R h) :
    ∃ G, Closed (M := M) R T G ∧ ∀ x, M.mem x R → ∀ y, M.mem y R →
      ∀ z, M.mem z R → (Triple (M := M) G x y z ↔ Rd_entry_d (M := M) x y h) := by
  obtainₛ U,hu := ⟪R × R⟫ using I
  obtainₛ V,hv := ⟪R × U⟫ using I
  obtainₛ G,hg := ⟪p ∈ V | ∃ x ∈ R, ∃ q ∈ U, ∃ y ∈ R, ∃ z ∈ R,
    kpair0_sat_l(p,x,q) ∧ kpair0_sat_l(q,y,z) ∧ rd_entry0_sat_l(x,y,h)⟫
  have graph x (hx : M.mem x R) y (hy : M.mem y R) z (hz : M.mem z R) :
      Triple (M := M) G x y z ↔ Rd_entry_d (M := M) x y h := by
    constructor
    · rintro ⟨q,eq,p,ep,hp⟩
      obtain ⟨_,x',_,q',_,y',_,z',_,ep',eq',hit⟩ := (hg p).mp hp
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M ep ep'
      obtain ⟨rfl,rfl⟩ := kpair_injective_l M eq eq'
      exact hit
    · intro hit
      obtain ⟨q,eq⟩ := I.total y z
      obtain ⟨p,ep⟩ := I.total x q
      have hq := (hu q).mpr ⟨y,hy,z,hz,eq⟩
      exact ⟨q,eq,p,ep,(hg p).mpr ⟨(hv p).mpr ⟨x,hx,q,hq,ep⟩,x,hx,q,hq,y,hy,z,hz,ep,eq,hit⟩⟩
  refine ⟨G,?_,graph⟩
  intro x hx y hy z hz miss
  obtain ⟨b,hb,xb⟩ := map.1.2.1 x hx
  have fy := (real.2 y).mp hy
  have fb := (real.2 b).mp hb
  have diff : ∃ i, M.mem i w ∧ ∃ j, Rd_entry_d (M := M) i j b ∧ ¬ Rd_entry_d (M := M) i j y := by
    apply Classical.byContradiction
    intro no
    apply miss
    apply (graph x hx y hy z hz).mpr
    have eq : b = y := by
      refine Fn0_d.ext_l Z.1 (fn0_of_function_l _ fb) (fn0_of_function_l _ fy) ?_
      intro i hi
      obtain ⟨j,_,ij⟩ := fb.2.2 i hi
      exact ⟨j,ij,Classical.byContradiction fun bad => no ⟨i,hi,j,ij,bad⟩⟩
    exact eq ▸ xb
  obtain ⟨i,hi,j,ij,bad⟩ := diff
  obtain ⟨n,hn,decide⟩ := map.2 x hx b hb xb i hi
  obtain ⟨m,sm,hm⟩ := real.1.1.2 i hi
  have fx := (real.2 x).mp hx
  have fz := (real.2 z).mp hz
  obtain ⟨s,fs,cs,_⟩ := ds_prefix_l I Z real.1 fx hn
  obtain ⟨t,ft,ct,_⟩ := ds_prefix_l I Z real.1 fy hm
  obtain ⟨u,fu,cu,_⟩ := ds_prefix_l I Z real.1 fz hn
  have sx := (ds_restrict_iff_l I fs fx.1).mp cs
  have ty := (ds_restrict_iff_l I ft fy.1).mp ct
  have uz := (ds_restrict_iff_l I fu fz.1).mp cu
  refine ⟨s,(finite s).mpr ⟨n,hn,fs⟩,t,(finite t).mpr ⟨m,hm,ft⟩,
    u,(finite u).mpr ⟨n,hn,fu⟩,sx,ty,uz,?_⟩
  intro a ha v hv' c hc sa tv _ hit
  have out := decide a ha v hv' ((graph a ha v hv' c hc).mp hit)
    (fun _ hk => match_prefix (Z := Z) fs fx sx sa hk) j ij
  exact bad (match_prefix (Z := Z) ft ((real.2 v).mp hv') tv ty sm.predecessor_mem j out)

variable (W : N.Models ZF) (inner : FullMap N M)
local_alias "e" => inner.map
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include inner in
/-- Recover the entire map in the inner model, including its
continuity. The outer map itself need not be given by an inner name. -/
theorem map_down {w r : N.Domain} {h : M.Domain} (small : Baire_d J w r)
    (big : Baire_d I (e w) (e r)) (map : Map (M := M) (e w) (e r) h) :
    ∃ g, Map (M := N) w r g ∧ ∀ x, N.mem x r → ∀ y, N.mem y r →
      (Rd_entry_d (M := N) x y g ↔ Rd_entry_d (M := M) (e x) (e y) h) := by
  obtain ⟨b,base⟩ := basis_exists W small
  obtain ⟨F,hF⟩ := ZF.fseq_space_exists_l I Z big.1 (e w)
  obtain ⟨G,closed,graph⟩ := closed_graph Z big hF map
  obtain ⟨c,_,code⟩ := read_closed_full Z W inner.inj inner.full base big hF closed
  let d := b.d
  let T := b.T
  let U := b.U
  let V := b.V
  let E := b.E
  let o := b.w
  have read x (hx : N.mem x r) y (hy : N.mem y r) :
      Read b c x y y ↔ Rd_entry_d (M := M) (e x) (e y) h :=
    (code x hx y hy y hy).trans
      (graph _ (inner.mem.mpr hx) _ (inner.mem.mpr hy) _ (inner.mem.mpr hy))
  obtainₛ g,fg,law := ⟪x ∈ r ↦ y ∈ r | y ∈ r ∧ Decodes(o,T,U,V,E,d,c,x,y,y)⟫ using J
  case total =>
    intro x hx
    obtain ⟨y,hy,xy⟩ := map.1.2.1 (e x) (inner.mem.mpr hx)
    obtain ⟨z,hz,rfl⟩ := (inner.full r y).mp hy
    exact ⟨z,hz,(read x hx z hz).mpr xy⟩
  case unique =>
    rintro x hx y z ⟨hy,xy⟩ ⟨hz,xz⟩
    exact inner.inj (map.1.2.2 _ (inner.mem.mpr hx) _ (inner.mem.mpr hy)
      _ (inner.mem.mpr hz) ((read x hx y hy).mp xy) ((read x hx z hz).mp xz))
  have eq x (hx : N.mem x r) y (hy : N.mem y r) :
      Rd_entry_d (M := N) x y g ↔ Rd_entry_d (M := M) (e x) (e y) h :=
    (law x y).trans ((and_iff_right hx).trans ((and_iff_right hy).trans (read x hx y hy)))
  refine ⟨g,⟨fn0_of_function_l _ fg,?_⟩,eq⟩
  intro x hx y hy xy i hi
  obtain ⟨m,hm,decide⟩ := map.2 _ (inner.mem.mpr hx) _ (inner.mem.mpr hy)
    ((eq x hx y hy).mp xy) _ (inner.mem.mpr hi)
  obtain ⟨n,hn,rfl⟩ := (inner.full w m).mp hm
  refine ⟨n,hn,?_⟩
  intro u hu v hv uv near j ij
  have edge := image_entry_iff_l e inner.inj inner.full (KP.exists_pair (ZF.modelsKP W)) Z.1
  refine (edge i j v).mpr (decide _ (inner.mem.mpr hu) _ (inner.mem.mpr hv)
    ((eq u hu v hv).mp uv) ?_ _ ((edge i j y).mp ij))
  intro k hk l kl
  obtain ⟨a,ha,rfl⟩ := (inner.full n k).mp hk
  obtain ⟨p,_,rfl⟩ := (inner.full w l).mp
    (((big.2 _).mp (inner.mem.mpr hx)).output_mem_of_pairMember kl)
  exact (edge a p u).mp (near a ha p ((edge a p x).mpr kl))

#print axioms map_down
end UltimateL.Sealing.Reduction
