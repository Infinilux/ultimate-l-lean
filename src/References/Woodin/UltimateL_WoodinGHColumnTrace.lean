import UltimateL_WoodinGHSelectedDescent

/-! A decoded lower column is exactly the trace of the upper column at
the same raw name. Lift a *lower* packed chart back up to guarantee that
the real represented by the chosen row has not changed. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory
open Definitional.Project InnerModel InnerModel.Relative Descriptive Internal Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing LargeCardinal
universe u v
variable {N : Structure.{v}} {M : Structure.{u}} (Z : M.Models ZF)
local_alias "I" => kp_pair_l (ZF.modelsKP Z)
variable {W : N.Models ZF} {p : GhNameQueryData W} {q : GhNameQueryData Z}
    {e : FullMap N M} (c : GhHcComparison p q e)
include c

set_option maxHeartbeats 650000 in
theorem gh_lift_chart_row {T H C i a : N.Domain}
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (h : p.HC H) (chart : GhCountedChart W p.ω p.R p.P T H C)
    (ia : Rd_entry_d i a C) :
    ∃ D, GhCountedChart Z q.ω q.R q.P (e.map T) (e.map H) D ∧
      Rd_entry_d (e.map i) (e.map a) D := by
  obtain ⟨r,rr,read⟩ := gh_encode_packed_chart W p.real idx chart.names
  have idx' : Kc_index_d I q.ω q.f q.g :=
    c.omega ▸ c.fst ▸ c.snd ▸ idx.image_l W Z e.map e.inj e.full p.real.1
  have up : M.IsSetFunctionFromTo I (e.map H) q.ω (e.map T) := c.omega ▸
    (image_function_l (hEN := Z.1) (hPN := KP.exists_pair (ZF.modelsKP Z)) e.map e.inj e.full chart.ground)
  have onto : M.IsSetSurjectiveOnto I (e.map H) q.ω (e.map T) := by
    intro y hy
    obtain ⟨t,ht,rfl⟩ := (e.full T y).mp hy
    obtain ⟨j,jw,hit⟩ := chart.onto t ht
    exact ⟨e.map j,c.omega ▸ e.mem.mpr jw,
      (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 j t H).mp hit⟩
  have rr' := real_image Z e.inj e.full W p.real q.real rr
  obtain ⟨D,df,dr⟩ := gh_decode_packed_chart Z q.real idx'
    (fn0_of_function_l (ZF.modelsKP Z) ((q.real.2 _).mp rr'))
  have rh := p.cover r rr
  have ah := p.cover a (chart.names.output_mem_of_pairMember ia)
  obtain ⟨iw,row⟩ := (read i a).mp ia
  have ih := p.trans _ p.wH _ iw
  refine ⟨D,?_,(dr _ _).mpr ⟨c.omega ▸ e.mem.mpr iw,?_⟩⟩
  · let v : Fin 5 → N.Domain := fun j => [p.ω,p.f,p.g,H,r].get j
    have owns : ∀ j, p.HC (v j) := Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH
      (Fin.cases h (Fin.cases rh (fun j => j.elim0)))))
    have eq : e.map ∘ v = (fun j : Fin 5 => [q.ω,q.f,q.g,e.map H,e.map r].get j) :=
      funext (Fin.cases c.omega (Fin.cases c.fst (Fin.cases c.snd (Fin.cases rfl
        (Fin.cases rfl (fun j => j.elim0))))))
    have hit := (c.elem (.conj hc_anchor_atoms_m hc_anchor_exhaust_m) v owns).mp
      ((hc_anchor_chart_truth_from_array W p h rh chart.ground chart.onto chart.names read).mpr chart)
    rw [eq] at hit
    exact (hc_anchor_chart_truth_from_array Z q (gh_hc_parameter_up Z c h) (q.cover _ rr')
      up onto df dr).mp hit
  · let v : Fin 6 → N.Domain := fun j => [p.ω,p.f,p.g,r,i,a].get j
    have owns : ∀ j, p.HC (v j) := Fin.cases p.wH (Fin.cases p.fH (Fin.cases p.gH
      (Fin.cases rh (Fin.cases ih (Fin.cases ah (fun j => j.elim0))))))
    have eq : e.map ∘ v = (fun j : Fin 6 => [q.ω,q.f,q.g,e.map r,e.map i,e.map a].get j) :=
      funext (Fin.cases c.omega (Fin.cases c.fst (Fin.cases c.snd (Fin.cases rfl
        (Fin.cases rfl (Fin.cases rfl (fun j => j.elim0)))))))
    have hit := (c.elem hc_packed_row_m v owns).mp ((hc_packed_row_truth W p rh ih ah).mpr row)
    rw [eq] at hit
    exact (hc_packed_row_truth Z q (q.cover _ rr') (gh_hc_parameter_up Z c ih)
      (gh_hc_parameter_up Z c ah)).mp hit

variable {Y F : M.Domain} {U G : N.Domain}
    (counted : ∀ a, Kh_counted_d p.ω a → p.HC a)
    (idx : Kc_index_d (kp_pair_l (ZF.modelsKP W)) p.ω p.f p.g)
    (choice : Rcc_d I q.ω q.R) (all : M.MemberSubset q.R Y)
    (wf : Wc_map_d q.R q.P Y F)
    (edge : ∀ a b x y, Rd_entry_d a x F → Rd_entry_d b y F →
      (Rd_entry_d a b q.P ↔ M.mem x y))
    (low : Wc_map_d p.R p.P U G)
include counted idx choice all wf edge low

theorem gh_simultaneous_real_name {x : N.Domain} (xr : N.mem x p.R) :
    ∃ a, N.mem a p.R ∧ Rd_entry_d a x G ∧ Rd_entry_d (e.map a) (e.map x) F := by
  obtain ⟨T,H,i,tr,h,h',fn,onto,ix,sub⟩ :=
    gh_real_chart_parameters Z c counted xr wf.transitive all
  obtain ⟨C,chart⟩ := hc_anchor_countable_chart_down Z c h h' fn onto tr idx choice sub wf edge
  obtain ⟨a,ar,ia⟩ := chart.names.2.2 i (fn.input_mem_of_pairMember ix)
  obtain ⟨y,_,ay⟩ := low.function.2.1 a ar
  have eq := gh_counted_chart_fixed W tr chart low (gh_hc_congr_down c wf edge) ix ia ay
  obtain ⟨D,up,ia'⟩ := gh_lift_chart_row Z c idx h chart ia
  have ix' := (image_entry_iff_l e.map e.inj e.full (KP.exists_pair (ZF.modelsKP W)) Z.1 i x H).mp ix
  obtain ⟨z,_,az⟩ := wf.function.2.1 (e.map a) (real_image Z e.inj e.full W p.real q.real ar)
  have eq' := gh_counted_chart_fixed Z (image_transitive_l e.map e.full tr) up wf
    (gh_forward_congr Z wf edge) ix' ia' az
  exact ⟨a,ar,eq ▸ ay,eq' ▸ az⟩

/-- Every real-set member of the lower collapse comes from an actual
upper column. This identifies the precise predicate for the local UB
certificate, without requesting UB for the entire lower model. -/
theorem gh_column_trace {B : N.Domain} (bu : N.mem B U) (sub : N.MemberSubset B p.R) :
    ∃ b A, N.mem b p.R ∧ Rd_entry_d b B G ∧ Rd_entry_d (e.map b) A F ∧
      ∀ x, N.mem x B ↔ N.mem x p.R ∧ M.mem (e.map x) A := by
  obtain ⟨b,br,bb⟩ := low.onto B bu
  obtain ⟨A,_,ba⟩ := wf.function.2.1 (e.map b) (real_image Z e.inj e.full W p.real q.real br)
  refine ⟨b,A,br,bb,ba,fun x => ?_⟩
  have test (xr : N.mem x p.R) : N.mem x B ↔ M.mem (e.map x) A := by
    obtain ⟨a,ar,ax,ax'⟩ := gh_simultaneous_real_name Z c counted idx choice all wf edge low xr
    exact (low.member_l W (gh_hc_congr_down c wf edge) ax bb).symm.trans
      ((gh_hc_old_edge c ar br).trans (edge _ _ _ _ ax' ba))
  exact ⟨fun h => ⟨sub x h,(test (sub x h)).mp h⟩,fun h => (test h.1).mpr h.2⟩

#print axioms gh_lift_chart_row
#print axioms gh_simultaneous_real_name
#print axioms gh_column_trace
end UltimateL.Intro.RankMarker
