import UltimateL_WoodinGHReadyPairSupport

/-! Unpack the actual ordinal-sequence computation into a single internal
history and the ordinal pairing certificates used at its entries. -/
namespace UltimateL.Intro.RankMarker
open YesMetaZFC.SetTheory YesMetaZFC.Model.Forcing.Internal
open Definitional.Project InnerModel InnerModel.Relative Internal Descriptive LargeCardinal FilterZF Pmax
open UltimateL.Sealing UltimateL.Sealing.Measure UltimateL.Sealing.Reduction
open UltimateL.Intro.Remark44.Bounded UltimateL.Intro.WeakCollapse
variable {M : Structure.{0}} (Z : M.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "J" => kp_pair_l K

variable {T U S κ : M.Domain}

def GhStepTape (T F H c : M.Domain) : Prop :=
  (∃ b a, Oc_read_d J F H b a ∧ GhPairCert J T b a c) ∨
    (¬ ∃ b a, Oc_read_d J F H b a) ∧ ∀ x, ¬ M.mem x c

def GhSeqTape (T w F c : M.Domain) : Prop :=
  ∃ n b H, M.mem H T ∧ M.mem n w ∧ M.IsOrdinalValuedSequence J F n ∧
    M.IsSequenceOfLength J H n ∧
    (∀ i, M.mem i n → ∀ y, Rd_entry_d i y H →
      ∃ L, M.IsRestrictionOf J L H i ∧ GhStepTape Z T F L y) ∧
    GhStepTape Z T F H b ∧ GhPairCert J T n b c

theorem gh_step_tape_down {F H c : M.Domain}
    (h : GhStepTape Z U F H c) (save : GhPairBelow J U T c) : GhStepTape Z T F H c := by
  rcases h with ⟨b,a,r,p⟩|miss
  · exact .inl ⟨b,a,r,(save b a p).1⟩
  exact .inr miss

section
variable (tr : M.TransitiveSet T) (nt : Nonempty {x // M.mem x T}) (rud : Rd_closed_d T)
local_alias "N" => rt_model_l T nt
local_alias "P" => gh_rud_pair Z rud
local_alias "I" => rt_pair_l tr nt Z.1 P

theorem gh_step_tape_read (F H d c : (N).Domain) (dom : (N).IsDomainOf I d H) :
    Oc_step_d I F H c ↔ GhStepTape Z T F.val H.val c.val := by
  have read := gh_rud_oc_read Z tr nt rud F H d
  constructor
  · intro h
    rcases h with ⟨b,a,r,p⟩|miss
    · exact .inl ⟨b.val,a.val,(read b a dom).mp r,(gh_pair_cert_read Z tr nt rud b a c).mp p⟩
    rcases gh_rud_oc_step_up Z tr nt rud F H d c dom (.inr miss) with ⟨b,a,r,_⟩|no
    · have keep := r
      obtain ⟨_,_,_,_,_,hb,ha,_⟩ := r
      let b' : (N).Domain := ⟨b,(rd_entry_transitive_l tr H.property hb).2⟩
      let a' : (N).Domain := ⟨a,(rd_entry_transitive_l tr F.property ha).2⟩
      exact (miss.1 ⟨b',a',(read b' a' dom).mpr keep⟩).elim
    exact .inr no
  rintro (⟨b,a,r,p⟩|⟨no,zero⟩)
  · let b' : (N).Domain := ⟨b,p.1⟩
    let a' : (N).Domain := ⟨a,p.2.1⟩
    exact .inl ⟨b',a',(read b' a' dom).mpr r,(gh_pair_cert_read Z tr nt rud b' a' c).mpr p⟩
  exact .inr ⟨fun ⟨b,a,r⟩ => no ⟨b.val,a.val,(read b a dom).mp r⟩,fun x => zero x.val⟩

theorem gh_restriction_stays {H i L : M.Domain} (ht : M.mem H T) (it : M.mem i T)
    (r : M.IsRestrictionOf J L H i) (closure : Rd_closed_d T) : M.mem L T := by
  obtain ⟨B,bt,ran⟩ := closure.exists_l K .range ht ht ht
  obtain ⟨G,gt,gr⟩ := gh_rud_restriction Z closure ht it bt
  have eq : G = L := Z.1.eq_of_same_members G L (fun p => by
    constructor
    · intro pg
      obtain ⟨a,ha,b,_,hp⟩ := gr.2.1 p pg
      obtain ⟨q,hq,ql⟩ := (r.2 a b).mpr ⟨ha,p,hp,gr.1 p pg⟩
      exact (J).unique hp hq ▸ ql
    intro pl
    obtain ⟨a,b,hp⟩ := r.1 p pl
    obtain ⟨ha,he⟩ := (r.2 a b).mp ⟨p,hp,pl⟩
    obtain ⟨q,hq,qg⟩ := (gr.2.2 a ha b ((ran b).mpr ⟨a,he⟩)).mpr he
    exact (J).unique hp hq ▸ qg)
  exact eq ▸ gt

set_option maxHeartbeats 1300000 in
theorem gh_seq_tape_read (w F c : (N).Domain) :
    Oc_seq_d I w F c ↔ GhSeqTape Z T w.val F.val c.val := by
  have en := rt_entry_l tr nt Z.1
  have rr := rt_restriction_l Z.1 (KP.exists_pair K) tr nt P
  have step := gh_step_tape_read Z tr nt rud F
  have seq := rt_sequence_l K tr nt P
  have os := rt_ordinal_sequence_l K tr nt P
  constructor
  · rintro ⟨n,b,nw,hf,⟨H,hh,final⟩,hc⟩
    refine ⟨n.val,b.val,H.val,H.property,nw,(os F n).mp hf,(seq H n).mp hh.1,?_,
      (step H n b hh.1.2.2).mp final,(gh_pair_cert_read Z tr nt rud n b c).mp hc⟩
    intro i hi y iy
    have own := rd_entry_transitive_l tr H.property iy
    let a : (N).Domain := ⟨i,own.1⟩
    let v : (N).Domain := ⟨y,own.2⟩
    obtain ⟨L,r,s⟩ := hh.2 a hi v ((en a v H).mpr iy)
    have dom := r.isDomainOf hh.1.2.2 (hh.1.1.transitive a hi)
    exact ⟨L.val,(rr L H a).mp r,(step L a v dom).mp s⟩
  rintro ⟨n,b,H,ht,nw,hf,hh,rows,final,hc⟩
  let n' : (N).Domain := ⟨n,hc.1⟩
  let b' : (N).Domain := ⟨b,hc.2.1⟩
  let H' : (N).Domain := ⟨H,ht⟩
  have hh' := (seq H' n').mpr hh
  refine ⟨n',b',nw,(os F n').mpr hf,⟨H',⟨hh',?_⟩,(step H' n' b' hh'.2.2).mpr final⟩,
    (gh_pair_cert_read Z tr nt rud n' b' c).mpr hc⟩
  intro i hi y iy
  obtain ⟨L,r,s⟩ := rows i.val hi y.val ((en i y H').mp iy)
  let l : (N).Domain := ⟨L,gh_restriction_stays Z ht i.property r rud⟩
  have cut := (rr l H' i).mpr r
  exact ⟨l,cut,(step l i y (cut.isDomainOf hh'.2.2 (hh'.1.transitive i hi))).mpr s⟩
end

#print axioms gh_seq_tape_read
end UltimateL.Intro.RankMarker
