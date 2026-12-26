import UBOrdinalRecordCode
namespace UltimateL.HODSeat.UBScaleSource
open YesMetaZFC.SetTheory Definitional.Project InnerModel Internal LargeCardinal Descriptive Pmax
open YesMetaZFC.Model.Forcing.Internal
open UltimateL.Sealing
universe u v
variable {M : Structure.{u}} {N : Structure.{v}} (Z : M.Models ZF) (W : N.Models ZF)
local_alias "K" => ZF.modelsKP Z
local_alias "I" => kp_pair_l K
local_alias "J" => kp_pair_l (ZF.modelsKP W)

include Z W in
theorem record_decode_read (e : FullMap N M) {A C X : N.Domain} {T : M.Domain}
    {R₀ : N.Domain → N.Domain → Prop} {R : M.Domain → M.Domain → Prop}
    (cut : ∀ t, N.mem t A ↔ N.mem t X ∧ ∃ c, N.mem c C ∧ R₀ t c)
    (eq : e.map A=T)
    (read : ∀ c, M.mem c (e.map C) ↔ ∃ t, M.mem t T ∧ R t c)
    (img : ∀ t c, R₀ t c → R (e.map t) (e.map c))
    (total : ∀ t, N.mem t X → ∃ c, R₀ t c)
    (uniq : ∀ t c d, R t c → R t d → c=d) :
    ∀ c, N.mem c C ↔ ∃ t, N.mem t A ∧ R₀ t c := by
  -- Keep the existing public parameter for compatibility.
  have _ := W
  have _ := Z
  intro c
  constructor
  · intro cc
    obtain ⟨t,tt,tc⟩ := (read _).mp (e.mem.mpr cc)
    obtain ⟨t₀,ta,rfl⟩ := (e.full A t).mp (eq.symm ▸ tt)
    obtain ⟨b,tb⟩ := total t₀ ((cut t₀).mp ta).1
    have same := e.inj (uniq _ _ _ (img t₀ b tb) tc)
    exact ⟨t₀,ta,same ▸ tb⟩
  · rintro ⟨t,ta,tc⟩
    exact e.mem.mp ((read _).mpr ⟨e.map t,eq ▸ e.mem.mpr ta,img t c tc⟩)

include Z W in
theorem pair_rel_decode (e : FullMap N M) {μ C : N.Domain} {T : M.Domain} (oμ : N.IsOrdinal μ)
    (sub : ∀ t, M.mem t T → ∃ a b, M.mem a (e.map μ) ∧ M.mem b (e.map μ) ∧ KPair_d M t a b)
    (law : PairRelCode Z T (e.map C)) :
    ∃ T₀, e.map T₀=T ∧ PairRelCode W T₀ C := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W J μ μ
  have ip := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  have sub' : M.MemberSubset T (e.map P) := fun t tt=>by
    obtain ⟨a,b,am,bm,ab⟩ := sub t tt
    exact (ip t).mpr ⟨a,am,b,bm,ab⟩
  have total t (tp : N.mem t P) : ∃ c, PairRecord W t c := by
    obtain ⟨a,am,b,bm,ab⟩ := (prod t).mp tp
    obtain ⟨c,_,code⟩ := pair_record_exists W (oμ.mem am) (oμ.mem bm) ab
    exact ⟨c,code⟩
  obtainₛ A,cut := ⟪t ∈ P | ∃ c ∈ C, PairRecord(t,c)⟫
  have eq := actual_record_decode Z W e sub' law cut (fun _ _=>pair_record_image Z W e) total
    (fun _ _ _=>pair_record_inj Z) (fun _ _ _=>pair_record_unique Z)
  exact ⟨A,eq,record_decode_read Z W e cut eq law (fun _ _=>pair_record_image Z W e) total
    (fun _ _ _=>pair_record_unique Z)⟩

include Z W in
theorem label_rel_decode (e : FullMap N M) {w μ C Q : N.Domain} {T : M.Domain}
    (hw : N.IsOmega w) (oμ : N.IsOrdinal μ) (words : Fseq_space_d J w w Q)
    (sub : ∀ t, M.mem t T → ∃ a s, M.mem a (e.map μ) ∧ M.mem s (e.map Q) ∧ KPair_d M t a s)
    (law : LabelRelCode Z (e.map w) T (e.map C)) :
    ∃ T₀, e.map T₀=T ∧ LabelRelCode W w T₀ C := by
  obtain ⟨P,prod⟩ := ZF.exists_cartesianProduct W J μ Q
  have ip := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  have sub' : M.MemberSubset T (e.map P) := fun t tt=>by
    obtain ⟨a,b,am,bm,ab⟩ := sub t tt
    exact (ip t).mpr ⟨a,am,b,bm,ab⟩
  have total t (tp : N.mem t P) : ∃ c, LabelRecord W w t c := by
    obtain ⟨a,am,s,sq,ap⟩ := (prod t).mp tp
    obtain ⟨n,nw,sf⟩ := (words s).mp sq
    obtain ⟨c,_,code⟩ := label_record_exists W hw (oμ.mem am) nw sf ap
    exact ⟨c,code⟩
  obtainₛ A,cut := ⟪t ∈ P | ∃ c ∈ C, LabelRecord(w,t,c)⟫
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have eq := actual_record_decode Z W e sub' law cut (fun _ _=>label_record_image Z W e hw) total
    (fun _ _ _=>label_record_inj Z hw') (fun _ _ _=>label_record_unique Z)
  exact ⟨A,eq,record_decode_read Z W e cut eq law (fun _ _=>label_record_image Z W e hw) total
    (fun _ _ _=>label_record_unique Z)⟩

include Z W in
theorem response_rel_decode (e : FullMap N M) {w C Q P : N.Domain} {T : M.Domain}
    (hw : N.IsOmega w) (words : Fseq_space_d J w w Q) (pair : N.IsCartesianProduct J P w w)
    (sub : ∀ t, M.mem t T → ∃ s j, M.mem s (e.map Q) ∧ M.mem j (e.map P) ∧ KPair_d M t s j)
    (law : ResponseRelCode Z (e.map w) T (e.map C)) :
    ∃ T₀, e.map T₀=T ∧ ResponseRelCode W w T₀ C := by
  obtain ⟨X,prod⟩ := ZF.exists_cartesianProduct W J Q P
  have ip := image_product_l (hEN:=Z.1) (hPN:=KP.exists_pair K) e.map e.inj e.full prod
  have sub' : M.MemberSubset T (e.map X) := fun t tt=>by
    obtain ⟨a,b,am,bm,ab⟩ := sub t tt
    exact (ip t).mpr ⟨a,am,b,bm,ab⟩
  have total t (tp : N.mem t X) : ∃ c, ResponseRecord W w t c := by
    obtain ⟨s,sQ,j,jP,tj⟩ := (prod t).mp tp
    obtain ⟨n,nw,sf⟩ := (words s).mp sQ
    obtain ⟨a,aw,b,bw,ab⟩ := (pair j).mp jP
    obtain ⟨c,_,code⟩ := response_record_exists W hw nw sf ((hw.isOrdinal (ZF.modelsKP W)).mem aw)
      ((hw.isOrdinal (ZF.modelsKP W)).mem bw) tj ab
    exact ⟨c,code⟩
  obtainₛ A,cut := ⟪t ∈ X | ∃ c ∈ C, ResponseRecord(w,t,c)⟫
  have hw' := image_omega_kp_l e.map e.inj e.full W K hw
  have eq := actual_record_decode Z W e sub' law cut (fun _ _=>response_record_image Z W e hw) total
    (fun _ _ _=>response_record_inj Z hw') (fun _ _ _=>response_record_unique Z)
  exact ⟨A,eq,record_decode_read Z W e cut eq law (fun _ _=>response_record_image Z W e hw) total
    (fun _ _ _=>response_record_unique Z)⟩

#print axioms pair_rel_decode
#print axioms label_rel_decode
#print axioms response_rel_decode
end UltimateL.HODSeat.UBScaleSource
